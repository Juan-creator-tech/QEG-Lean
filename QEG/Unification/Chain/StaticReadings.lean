module

public import QEG.Unification.Chain.StaticConstants
public import QEG.Unification.Chain.ReturnCircle
public import QEG.PaperIII.TraceShear

/-!
# The unit fields of the two static blocks (Paper III, Lemmas «The unit phase is the unit shear angle» and «The unit
energy is the unit relative volume change», Theorem 10.29)

**Starting points**: the return circle of the strain polarization and its weight two (`circ2`, `rotation_double`,
`circ2_trivial_iff`), the first variation of the natural volume (`jacobi_log_det`), the two static laws
(`static_product`).

* `phase_half_angle`: a phase `θ` is realized by a rotation of the transverse frame by an angle `φ(θ)` continuous in
  `θ` with `φ(0) = 0`; the weight two of the strain forces `φ(θ) = θ/2`.
* `odd_transport`: a homogeneous displacement that carries one real datum along one unit vector `a` and depends on
  position only through the coordinate of the link direction `e` is the rank-one gradient `γ a ⊗ e`.
* `unit_phase_shear`: without dilatation `a ⊥ e`; the rotation part of the gradient is the rotation of the frame, so
  `γ = θ`; the unit phase is the simple shear of angle one, whose strain `S_ph` is symmetric, traceless, with
  `tr S_ph² = 1/2`.
* `energy_conjugate`, `unit_energy_volume`: the extensive energy is conjugate to the relative volume change `tr S` with
  unit coefficient; the unit field of the energy chart on the trace line is `S_E = I/3`.
* `static_reciprocity_readings`: Coulomb's law read on `S_ph` and Newton's law read on `S_E` give `𝒢 K_e = 3/5`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.Unification QEG.PaperI QEG.PaperII

/-! ### the phase is a rotation of the transverse frame by half its angle -/

/-- **A phase `θ` is a rotation of the transverse frame by `θ/2`** (Paper III, proof of «The unit phase is the unit
shear angle», «Phase as frame rotation»; Paper II, the return of the TT fibre and its weight two): if the rotation
`φ(θ)` that realizes the phase `θ` on the transverse traceless fibre depends continuously on `θ` and vanishes at
`θ = 0`, then `φ(θ) = θ/2`. -/
theorem phase_half_angle {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 0)
    (hφ : ∀ θ s, circ2 θ s = rotS (φ θ) s) (θ : ℝ) : φ θ = θ / 2 := by
  have hπ := Real.pi_pos
  -- `θ − 2φ(θ)` is a multiple of `2π`
  have hm : ∀ t, ∃ m : ℤ, t - 2 * φ t = m * (2 * Real.pi) := fun t => by
    refine (circ2_trivial_iff _).1 fun s => ?_
    have h1 := hφ t (circ2 (-(2 * φ t)) s)
    rw [rotation_double, ← circ2_add, ← circ2_add, show 2 * φ t + -(2 * φ t) = 0 by ring, circ2_zero] at h1
    rw [show t - 2 * φ t = t + -(2 * φ t) by ring]
    exact h1
  set g : ℝ → ℝ := fun t => (t - 2 * φ t) / (2 * Real.pi) with hg
  have gc : Continuous g := by fun_prop
  have gint : ∀ t, ∃ m : ℤ, g t = m := fun t => by
    obtain ⟨m, hm⟩ := hm t
    exact ⟨m, by rw [hg]; simp only; rw [hm]; field_simp⟩
  have g0 : g 0 = 0 := by simp [hg, h0]
  -- an integer-valued continuous function vanishing at `0` vanishes: a value `m ≠ 0` at `t` gives, by the intermediate
  -- value theorem, the value `m/2` between `0` and `t`, an integer `k` with `|k| < |m|`; descend on `|m|`
  have key : ∀ n : ℕ, ∀ t, ∀ m : ℤ, g t = m → m.natAbs ≤ n → m = 0 := by
    intro n
    induction n with
    | zero => intro t m _ hm; omega
    | succ n ih =>
      intro t m hmt hmn
      by_contra hm0
      have hmem : (m : ℝ) / 2 ∈ Set.uIcc (g 0) (g t) := by
        rw [g0, hmt]
        rcases lt_or_gt_of_ne (show (m : ℝ) ≠ 0 by exact_mod_cast hm0) with h | h
        · exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
        · exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      obtain ⟨c, -, hc2⟩ := intermediate_value_uIcc gc.continuousOn hmem
      obtain ⟨k, hk⟩ := gint c
      rw [hk] at hc2
      have h2k : (2 * k : ℤ) = m := by exact_mod_cast (by linarith : (2 * k : ℝ) = m)
      have hk0 : k ≠ 0 := by intro h; apply hm0; omega
      have hkn : k.natAbs ≤ n := by omega
      exact hk0 (ih c k hk hkn)
  have gz : ∀ t, g t = 0 := fun t => by
    obtain ⟨m, hmt⟩ := gint t
    rw [hmt, key m.natAbs t m hmt le_rfl]; simp
  have := gz θ
  rw [hg] at this
  simp only at this
  have h2 : θ - 2 * φ θ = 0 := by
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h (by positivity)
  linarith

/-! ### the transport of the odd block is a rank-one gradient -/

/-- **The transport of the odd block** (Paper III, proof of «The unit phase is the unit shear angle», «Transport of the
odd block»): a homogeneous displacement gradient `X` whose displacement depends on position only through the
coordinate along the unit link direction `e` (the block is odd under the translation along `e` alone) and carries one
real datum along one fixed vector `a` (the block is one-dimensional) is `γ a ⊗ e`. -/
theorem odd_transport {a e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hdep : ∀ x y : Fin 3 → ℝ, x ⬝ᵥ e = y ⬝ᵥ e → X *ᵥ x = X *ᵥ y)
    (hrange : ∀ x, ∃ c : ℝ, X *ᵥ x = c • a) : ∃ γ : ℝ, X = γ • vecMulVec a e := by
  obtain ⟨γ, hγ⟩ := hrange e
  refine ⟨γ, ?_⟩
  have hx : ∀ x : Fin 3 → ℝ, X *ᵥ x = (x ⬝ᵥ e) • (γ • a) := fun x => by
    have h1 := hdep x ((x ⬝ᵥ e) • e) (by rw [smul_dotProduct, he, smul_eq_mul, mul_one])
    rw [h1, mulVec_smul, hγ]
  ext i j
  have := congrFun (hx (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, single_one_dotProduct] at this
  rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, this]
  ring

/-! ### the unit phase is the unit shear angle -/

/-- the rotation generator of the oriented plane `(a, e)` -/
def planeJ (a e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec a e - vecMulVec e a

theorem vmv_mul (a b c d : Fin 3 → ℝ) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem planeJ_mulVec {a e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) (hae : a ⬝ᵥ e = 0) : planeJ a e *ᵥ e = a := by
  rw [planeJ, sub_mulVec]
  ext i
  simp only [Pi.sub_apply, mulVec, vecMulVec_apply, dotProduct]
  simp only [dotProduct] at he hae
  have h1 : ∑ x, a i * e x * e x = a i := by
    rw [show ∑ x, a i * e x * e x = a i * ∑ x, e x * e x from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, he, mul_one]
  have h2 : ∑ x, e i * a x * e x = 0 := by
    have : ∑ x, e i * a x * e x = e i * ∑ x, a x * e x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hae, mul_zero]
  rw [h1, h2, sub_zero]

/-- **The unit phase is the simple shear of angle one** (Paper III, Lemma «The unit phase is the unit shear angle»):
for the transported gradient `X` of the odd block of a phase `θ` — nonzero, since a rigid rotation has zero comparison
norm while the phase line has positive stiffness, and without dilatation (`tr X = 0`) — whose rotation part, the
infinitesimal rotation of the frame realized by the deformation (cited, first-order polar decomposition), is the
rotation `φ(θ)` of the frame that realizes the phase, the gradient is `θ a ⊗ e` with `a ⊥ e`; for `θ = 1` its strain is
symmetric, traceless and has `tr S² = 1/2`. The deformation considered is the one that carries the phase: its frame
rotation is the rotation `φ(θ)` that realizes the phase (`hrot`), and its strain lies in the fibre `W_TT` on which the
return group acts, whose elements are traceless (`hTT`); `tr X = 0` follows. -/
theorem unit_phase_shear {a e : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (he : e ⬝ᵥ e = 1) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hdep : ∀ x y : Fin 3 → ℝ, x ⬝ᵥ e = y ⬝ᵥ e → X *ᵥ x = X *ᵥ y)
    (hrange : ∀ x, ∃ c : ℝ, X *ᵥ x = c • a) (hX0 : X ≠ 0) (hTT : trace ((1 / 2 : ℝ) • (X + Xᵀ)) = 0)
    {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 0) (hφ : ∀ θ s, circ2 θ s = rotS (φ θ) s) {θ : ℝ}
    (hrot : (1 / 2 : ℝ) • (X - Xᵀ) = φ θ • planeJ a e) :
    a ⬝ᵥ e = 0 ∧ X = θ • vecMulVec a e ∧
      (θ = 1 → ((1 / 2 : ℝ) • (X + Xᵀ))ᵀ = (1 / 2 : ℝ) • (X + Xᵀ) ∧ trace ((1 / 2 : ℝ) • (X + Xᵀ)) = 0 ∧
        trace ((1 / 2 : ℝ) • (X + Xᵀ) * ((1 / 2 : ℝ) • (X + Xᵀ))) = 1 / 2) := by
  have htr : trace X = 0 := by
    rw [trace_smul, trace_add, trace_transpose, smul_eq_mul] at hTT; linarith
  obtain ⟨γ, hX⟩ := odd_transport he hdep hrange
  have hγ : γ ≠ 0 := fun h => hX0 (by rw [hX, h, zero_smul])
  have hae : a ⬝ᵥ e = 0 := by
    have h1 : trace X = γ * (a ⬝ᵥ e) := by
      rw [hX, trace_smul, trace_vecMulVec, smul_eq_mul]
    rcases mul_eq_zero.1 (h1 ▸ htr) with h | h
    · exact absurd h hγ
    · exact h
  have hea : e ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hae
  have hskew : (1 / 2 : ℝ) • (X - Xᵀ) = (γ / 2) • planeJ a e := by
    rw [hX, transpose_smul, transpose_vecMulVec, planeJ, ← smul_sub, smul_smul]; ring_nf
  have hγθ : γ = θ := by
    have h1 := congrArg (fun M => M *ᵥ e) (hskew.symm.trans hrot)
    simp only [smul_mulVec, planeJ_mulVec he hae] at h1
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_dotProduct] at ha; exact zero_ne_one ha
    have h2 : γ / 2 = φ θ := smul_left_injective ℝ ha0 h1
    rw [phase_half_angle hc h0 hφ θ] at h2
    linarith
  subst hγθ
  refine ⟨hae, hX, fun h1 => ?_⟩
  subst h1
  have hsym : (1 / 2 : ℝ) • (X + Xᵀ) = (1 / 2 : ℝ) • (vecMulVec a e + vecMulVec e a) := by
    rw [hX, one_smul, transpose_vecMulVec]
  rw [hsym]
  refine ⟨by rw [transpose_smul, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm], ?_, ?_⟩
  · rw [trace_smul, trace_add, trace_vecMulVec, trace_vecMulVec, hae, hea]; simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, vmv_mul, vmv_mul, vmv_mul, vmv_mul, he, ha,
      hae, hea]
    simp only [trace_smul, trace_add, trace_vecMulVec, ha, he, smul_eq_mul, zero_smul, trace_zero]
    norm_num

/-! ### the unit energy is the unit relative volume change -/

/-- **The extensive energy is conjugate to the relative volume change with unit coefficient** (Paper III, proof of
«The unit energy is the unit relative volume change», «Unit field of the energy chart»): the first variation of the
logarithm of the self-measured volume under a homogeneous strain `S` is `tr S`, so `δE = E tr S`. -/
theorem energy_conjugate (S : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t • S).det) (trace S) 0 := by
  have := QEG.PaperIII.jacobi_log_det (1 : Matrix (Fin 3) (Fin 3) ℝ) S (by simp)
  simpa using this

/-- **The unit field of the energy chart** (Paper III, Lemma «The unit energy is the unit relative volume change»):
the element of the trace line whose conjugate coordinate `tr S` is one is `S_E = I/3`. -/
theorem unit_energy_volume {t : ℝ} (h : trace (t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1) :
    t • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 / 3 : ℝ) • 1 ∧ traceFree ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ∧
      trace ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
  have ht : t = 1 / 3 := by
    simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h; push_cast at h; linarith
  refine ⟨by rw [ht], ?_, ?_⟩
  · simp only [traceFree, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; norm_num
  · simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; norm_num


/-! ### the two static constants read on the two unit fields -/

/-- **Static modal reciprocity on the unit fields** (Paper III, Theorem 10.29): Coulomb's law read as a flux on the unit
phase strain `S_ph` of a transverse block (`unit_phase_shear`) and Newton's law read as a force on the unit energy
field `S_E = I/3` (`unit_energy_volume`) give `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5` (`static_product`). -/
theorem static_reciprocity_readings {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (C : StaticCell 𝒲)
    {a e : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (he : e ⬝ᵥ e = 1) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hdep : ∀ x y : Fin 3 → ℝ, x ⬝ᵥ e = y ⬝ᵥ e → X *ᵥ x = X *ᵥ y)
    (hrange : ∀ x, ∃ c : ℝ, X *ᵥ x = c • a) (hX0 : X ≠ 0) (hTT : trace ((1 / 2 : ℝ) • (X + Xᵀ)) = 0)
    {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 0) (hφ : ∀ θ s, circ2 θ s = rotS (φ θ) s)
    (hrot : (1 / 2 : ℝ) • (X - Xᵀ) = φ 1 • planeJ a e) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ E, C.energy E = κ * comparison E) ∧ 9 / κ * (κ / 15) = 3 / 5 ∧
      ∀ Ke KE : ℝ, (∀ q : ℝ, C.energy (q • ((1 / 2 : ℝ) • (X + Xᵀ))) = Ke * q ^ 2) →
        (∀ q : ℝ, C.energy (q • ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = KE * q ^ 2) →
        ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ), (Bᵀ * B).PosDef →
          (∀ J : n → ℝ, IsLeast (Set.range fun u : n → ℝ => KE / 2 * (u ⬝ᵥ (Bᵀ * B) *ᵥ u) - J ⬝ᵥ u)
            (forceMin (Bᵀ * B) KE J)) ∧
          (∀ J : n → ℝ, IsLeast ((fun D : m → ℝ => Ke / 2 * (D ⬝ᵥ D)) '' {D | Bᵀ *ᵥ D = J})
            (fluxMin (Bᵀ * B) Ke J)) ∧
          ∀ 𝒢 Kc : ℝ, StaticLaws B KE Ke 𝒢 Kc ↔ 𝒢 = 9 / κ ∧ Kc = κ / 15 := by
  obtain ⟨-, -, hS⟩ := unit_phase_shear ha he hdep hrange hX0 hTT hc h0 hφ hrot
  obtain ⟨-, hE1, hE2⟩ := unit_energy_volume (t := 1 / 3)
    (by simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; norm_num)
  obtain ⟨κ, hκ, hE, h35, hall⟩ := static_product h𝒲 C
  refine ⟨κ, hκ, hE, h35, fun Ke KE hKe hKE => hall _ _ (hS rfl) ⟨?_, hE1, hE2⟩ Ke KE hKe hKE⟩
  rw [transpose_smul, transpose_one]


/-- the hypotheses of `unit_phase_shear` are met: the simple shear `e₁ ⊗ e₂` at the phase `1`, with the frame
rotation `φ(θ) = θ/2` of the return circle -/
theorem unit_phase_shear_nonvacuous :
    let a : Fin 3 → ℝ := Pi.single 0 1
    let e : Fin 3 → ℝ := Pi.single 1 1
    let X := vecMulVec a e
    a ⬝ᵥ a = 1 ∧ e ⬝ᵥ e = 1 ∧ (∀ x y : Fin 3 → ℝ, x ⬝ᵥ e = y ⬝ᵥ e → X *ᵥ x = X *ᵥ y) ∧
      (∀ x, ∃ c : ℝ, X *ᵥ x = c • a) ∧ X ≠ 0 ∧ trace ((1 / 2 : ℝ) • (X + Xᵀ)) = 0 ∧
      Continuous (fun θ : ℝ => θ / 2) ∧ (fun θ : ℝ => θ / 2) 0 = 0 ∧
      (∀ θ s, circ2 θ s = rotS ((fun θ : ℝ => θ / 2) θ) s) ∧
      (1 / 2 : ℝ) • (X - Xᵀ) = (fun θ : ℝ => θ / 2) 1 • planeJ a e := by
  intro a e X
  have hX : ∀ x : Fin 3 → ℝ, X *ᵥ x = (e ⬝ᵥ x) • a := fun x => by
    ext i; simp [X, mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  refine ⟨by simp [a], by simp [e], fun x y h => ?_, fun x => ⟨e ⬝ᵥ x, hX x⟩, ?_, ?_, by fun_prop, by simp,
    fun θ s => ?_, ?_⟩
  · rw [hX, hX, dotProduct_comm, h, dotProduct_comm]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [X, a, e, vecMulVec_apply] at this
  · simp [X, trace_vecMulVec, trace_transpose, a, e]
  · rw [rotation_double]; congr 1; ring
  · simp only [planeJ, X, transpose_vecMulVec]

end QEG.Unification.Chain
