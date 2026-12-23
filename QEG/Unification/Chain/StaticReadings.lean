module

public import QEG.Unification.Chain.StaticConstants
public import QEG.Unification.Chain.ReturnCircle
public import QEG.PaperIII.TraceShear
public import QEG.Gravity.AlphaStructure
public import QEG.PaperIII.ExchangeGram
public import QEG.PaperIII.StoragePort
public import QEG.PaperIII.CubeSpectra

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

/-- `Matrix.vecMulVec_mul_vecMulVec` with the scalar taken out -/
theorem vmv_mul (a b c d : Fin 3 → ℝ) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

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


/-! ### the displacement that carries the odd block of a link -/

open QEG.Gravity.Alpha in
/-- the character of one link of direction `i` of the cell -/
def linkChar (i : Fin 3) : Fin 3 → Bool := fun j => decide (j = i)

open QEG.Gravity.Alpha in
theorem walsh_linkChar (i : Fin 3) (c : Fin 3 → Bool) : walsh (linkChar i) c = if c i then -1 else 1 := by
  fin_cases i <;> simp [walsh, linkChar, Fin.prod_univ_three] <;> split_ifs <;> simp_all

/-- the position of the corner `c` of the cell, from its center -/
noncomputable def cellPos (c : Fin 3 → Bool) : Fin 3 → ℝ := fun j => if c j then 1 / 2 else -1 / 2

open QEG.Gravity.Alpha in
/-- **The displacement that carries the odd block of a link** (Paper III, proof of «The unit phase is the unit shear
angle», «Transport of the odd block»; the phase source is the odd character of one link, Theorem «first Haar
coefficient»): a homogeneous displacement gradient `X` whose displacement at the corners of the cell is the character
of the link times one vector `w`. -/
structure OddLinkDisplacement (i : Fin 3) where
  X : Matrix (Fin 3) (Fin 3) ℝ
  w : Fin 3 → ℝ
  carries : ∀ c, X *ᵥ cellPos c = walsh (linkChar i) c • w

theorem cellPos_flip (c : Fin 3 → Bool) (j : Fin 3) (hc : c j = false) :
    cellPos (QEG.Gravity.Alpha.flipAt c j) = cellPos c + Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [cellPos, QEG.Gravity.Alpha.flipAt, hc]; norm_num
  · simp [cellPos, QEG.Gravity.Alpha.flipAt, hk, Pi.single_apply]

/-- **The odd block changes only across its link**: the gradient kills every direction other than the link, and on
the link it is `−2 w`. -/
theorem OddLinkDisplacement.mulVec_single {i : Fin 3} (D : OddLinkDisplacement i) (j : Fin 3) :
    D.X *ᵥ Pi.single j 1 = if j = i then (-2 : ℝ) • D.w else 0 := by
  have h := D.carries (QEG.Gravity.Alpha.flipAt (fun _ => false) j)
  rw [cellPos_flip _ j rfl, mulVec_add, D.carries] at h
  rw [walsh_linkChar, walsh_linkChar] at h
  by_cases hj : j = i
  · subst hj
    simp [QEG.Gravity.Alpha.flipAt] at h
    rw [if_pos rfl, mulVec_single_one]
    have : D.X.col j = -D.w - D.w := by rw [← h]; abel
    rw [this]; module
  · simp [QEG.Gravity.Alpha.flipAt, Ne.symm hj, hj] at h
    rw [if_neg hj, mulVec_single_one]; exact h

theorem OddLinkDisplacement.mulVec_eq {i : Fin 3} (D : OddLinkDisplacement i) (x : Fin 3 → ℝ) :
    D.X *ᵥ x = (-2 * x i) • D.w := by
  have hx : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [mulVec_sum]
  simp_rw [mulVec_smul, D.mulVec_single]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, smul_zero]) (by simp)]
  rw [if_pos rfl, smul_smul, mul_comm]

/-- **The coupling of the phase line through one relation is a multiple of its odd projector** (Paper III, Theorem
«Exact normalization of the first-Haar insertion», proof): an operator on the two endpoint values of one relation that
commutes with their exchange and vanishes on the even line is `c P₋`, `P₋ f = (f − f ∘ not)/2`; the odd line is
one-dimensional. -/
theorem odd_endpoint_operator (σ : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) (hcomm : ∀ f, σ (f ∘ not) = σ f ∘ not)
    (heven : σ (fun _ => 1) = 0) : ∃ c : ℝ, ∀ f b, σ f b = c * ((f b - f (!b)) / 2) := by
  set δ : Bool → Bool → ℝ := fun b' b => if b = b' then 1 else 0
  set v := σ (δ false)
  have hδt : δ true = δ false ∘ not := by funext b; cases b <;> simp [δ]
  have hsum : δ false + δ true = fun _ => 1 := by funext b; cases b <;> simp [δ]
  have hvt : σ (δ true) = v ∘ not := by rw [hδt, hcomm]
  have hv : v ∘ not = -v := by
    have h := congrArg σ hsum
    rw [map_add, heven, hvt] at h
    funext b; have := congrFun h b; simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply] at this ⊢
    simp only [Pi.neg_apply]; linarith
  have hf : ∀ f : Bool → ℝ, f = f false • δ false + f true • δ true := fun f => by
    funext b; cases b <;> simp [δ]
  refine ⟨2 * v false, fun f b => ?_⟩
  have hvb : v true = -v false := by have := congrFun hv false; simpa using this
  conv_lhs => rw [hf f, map_add, map_smul, map_smul, hvt]
  cases b <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Bool.not_true,
    Bool.not_false, hvb] <;> (try rw [show σ (δ false) true = v true from rfl, hvb]) <;> ring

/-- **The displacement carried by the odd block of a relation** (Paper III, proof of «The unit phase is the unit shear
angle», «Transport of the odd block»): a homogeneous displacement gradient whose displacement at the corners of the
cell lies in the range of the odd projector `P₋,ᵢ = (I − Tᵢ)/2` of the relation `i` through which the phase line couples
(`odd_endpoint_operator`): it changes sign under the exchange `Tᵢ` of the two endpoints of that relation. -/
structure OddBlockDisplacement (i : Fin 3) where
  X : Matrix (Fin 3) (Fin 3) ℝ
  odd : ∀ c, X *ᵥ cellPos (QEG.Gravity.Alpha.flipAt c i) = -(X *ᵥ cellPos c)

/-- the term of the relation `i` in the energy operator of the relations (`Incidence.op`) -/
noncomputable def relationTerm {𝒲 : World} (I : Incidence 𝒲) (i : Fin 3) (f : (Fin 3 → Bool) → ℝ)
    (c : Fin 3 → Bool) : ℝ := I.κ i * (f c - f (QEG.Gravity.Alpha.flipAt c i))

theorem flipAt_flipAt (c : Fin 3 → Bool) (i : Fin 3) :
    QEG.Gravity.Alpha.flipAt (QEG.Gravity.Alpha.flipAt c i) i = c := by
  funext k; by_cases hk : k = i
  · subst hk; simp [QEG.Gravity.Alpha.flipAt]
  · simp [QEG.Gravity.Alpha.flipAt, Function.update_apply, hk]

/-- **The relation couples through its odd coordinate**: on the two endpoint values of the relation `i` its term is
`2κᵢ P₋` (`odd_endpoint_operator`), so it changes sign under the exchange of the two ends. -/
theorem relationTerm_odd {𝒲 : World} (I : Incidence 𝒲) (i : Fin 3) (f : (Fin 3 → Bool) → ℝ) (c : Fin 3 → Bool) :
    relationTerm I i f (QEG.Gravity.Alpha.flipAt c i) = -relationTerm I i f c := by
  unfold relationTerm; rw [flipAt_flipAt]; ring

/-- the term of one relation, on the two endpoint values of the relation, is `2κᵢ P₋` -/
theorem relationTerm_endpoint {𝒲 : World} (I : Incidence 𝒲) (i : Fin 3) :
    ∃ c : ℝ, ∀ (g : Bool → ℝ) (b : Bool), I.κ i * (g b - g (!b)) = c * ((g b - g (!b)) / 2) := by
  let σ : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) :=
    { toFun := fun g b => I.κ i * (g b - g (!b))
      map_add' := fun g h => by funext b; simp only [Pi.add_apply]; ring
      map_smul' := fun r g => by funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  obtain ⟨c, hc⟩ := odd_endpoint_operator σ (fun g => by funext b; simp [σ]) (by funext b; simp [σ])
  exact ⟨c, fun g b => hc g b⟩

/-- **The displacement of the phase source of a relation** (Paper III, «Transport of the odd block»; Theorem «Exact
normalization of the first-Haar insertion»: the phase line couples through the odd endpoint coordinate of the relation
`i`): a homogeneous displacement gradient whose displacement at the corners of the cell is the term of the relation
`i` of the incidence operator, applied to a datum `f`, times one vector `w`. -/
structure PhaseDisplacement {𝒲 : World} (I : Incidence 𝒲) (i : Fin 3) where
  f : (Fin 3 → Bool) → ℝ
  w : Fin 3 → ℝ
  X : Matrix (Fin 3) (Fin 3) ℝ
  carries : ∀ c, X *ᵥ cellPos c = relationTerm I i f c • w

/-- the displacement of the phase source is carried by the odd block of its relation -/
def PhaseDisplacement.toOddBlock {𝒲 : World} {I : Incidence 𝒲} {i : Fin 3} (D : PhaseDisplacement I i) :
    OddBlockDisplacement i where
  X := D.X
  odd c := by rw [D.carries, D.carries, relationTerm_odd, neg_smul]

open QEG.Gravity.Alpha in
/-- **The odd block of a relation is carried by the character of its link**: oddness under `Tᵢ` alone of a homogeneous
displacement makes it the odd link character times one vector. -/
noncomputable def OddBlockDisplacement.toLink {i : Fin 3} (D : OddBlockDisplacement i) : OddLinkDisplacement i where
  X := D.X
  w := (-1 / 2 : ℝ) • (D.X *ᵥ Pi.single i 1)
  carries c := by
    have hpos : ∀ c : Fin 3 → Bool, c i = false → D.X *ᵥ cellPos c = (-1 / 2 : ℝ) • (D.X *ᵥ Pi.single i 1) := by
      intro c hc
      have h := D.odd c
      rw [cellPos_flip c i hc, mulVec_add] at h
      have : (2 : ℝ) • (D.X *ᵥ cellPos c) = -(D.X *ᵥ Pi.single i 1) := by
        rw [two_smul]; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
      rw [show D.X *ᵥ cellPos c = (1 / 2 : ℝ) • ((2 : ℝ) • (D.X *ᵥ cellPos c)) by rw [smul_smul]; norm_num, this]
      module
    rw [walsh_linkChar]
    by_cases hc : c i
    · rw [if_pos hc]
      have hc' : flipAt c i i = false := by simp [flipAt, hc]
      have h := D.odd (flipAt c i)
      have hff : flipAt (flipAt c i) i = c := by
        funext k; by_cases hk : k = i
        · subst hk; simp [flipAt]
        · simp [flipAt, Function.update_apply, hk]
      rw [hff, hpos _ hc'] at h
      rw [h]; module
    · rw [if_neg hc, one_smul]
      exact hpos c (by simpa using hc)

/-- **The unit phase is the simple shear of angle one**, for the displacement that carries the odd block of the link
`i`: the transport properties of `unit_phase_shear` are consequences of the odd block, with `a` the direction of the
carried vector `w`. -/
theorem unit_phase_shear_link {i : Fin 3} (D : OddLinkDisplacement i) {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (hwa : ∃ c : ℝ, D.w = c • a) (hX0 : D.X ≠ 0) (hTT : trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0)
    {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 0) (hφ : ∀ θ s, circ2 θ s = rotS (φ θ) s) {θ : ℝ}
    (hrot : (1 / 2 : ℝ) • (D.X - D.Xᵀ) = φ θ • planeJ a (Pi.single i 1)) :
    a ⬝ᵥ Pi.single i 1 = 0 ∧ D.X = θ • vecMulVec a (Pi.single i 1) ∧
      (θ = 1 → ((1 / 2 : ℝ) • (D.X + D.Xᵀ))ᵀ = (1 / 2 : ℝ) • (D.X + D.Xᵀ) ∧
        trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 ∧
        trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ) * ((1 / 2 : ℝ) • (D.X + D.Xᵀ))) = 1 / 2) := by
  obtain ⟨c, hc'⟩ := hwa
  refine unit_phase_shear ha (by simp) (fun x y hxy => ?_) (fun x => ⟨-2 * x i * c, ?_⟩) hX0 hTT hc h0 hφ hrot
  · have hx : x i = y i := by simpa using hxy
    rw [D.mulVec_eq, D.mulVec_eq, hx]
  · rw [D.mulVec_eq, hc', smul_smul]


theorem trace_planeJ_sq (a b : Fin 3 → ℝ) :
    trace (planeJ a b * planeJ a b) = 2 * (a ⬝ᵥ b) ^ 2 - 2 * ((a ⬝ᵥ a) * (b ⬝ᵥ b)) := by
  simp only [planeJ, sub_mul, mul_sub, vmv_mul, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm b a]; ring

/-- **The unit phase is the simple shear of angle one, in the oriented transverse plane** (Paper III, Lemma «The unit
phase is the unit shear angle»: «Let `E` be the oriented transverse plane of a characteristic direction»): for the
displacement that carries the odd block of the link `i`, whose strain lies in the fibre `W_TT` (traceless) and whose
frame rotation is the rotation `φ(1)` of the oriented plane `E = span(e₁, e₂)` that realizes the unit phase, the strain
`S_ph` is symmetric, traceless and has `tr S_ph² = 1/2`. A rigid rotation is excluded by the form of the transported
gradient, of rank one, whose skew part vanishes with it. -/
theorem unit_phase_shear_plane {i : Fin 3} (D : OddLinkDisplacement i) {e₁ e₂ : Fin 3 → ℝ} (h₁ : e₁ ⬝ᵥ e₁ = 1)
    (h₂ : e₂ ⬝ᵥ e₂ = 1) (h₁₂ : e₁ ⬝ᵥ e₂ = 0) (hTT : trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0)
    {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 0) (hφ : ∀ θ s, circ2 θ s = rotS (φ θ) s)
    (hrot : (1 / 2 : ℝ) • (D.X - D.Xᵀ) = φ 1 • planeJ e₁ e₂) :
    D.X ≠ 0 ∧ ((1 / 2 : ℝ) • (D.X + D.Xᵀ))ᵀ = (1 / 2 : ℝ) • (D.X + D.Xᵀ) ∧
      trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 ∧
      trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ) * ((1 / 2 : ℝ) • (D.X + D.Xᵀ))) = 1 / 2 := by
  set e : Fin 3 → ℝ := Pi.single i 1
  set u : Fin 3 → ℝ := (-2 : ℝ) • D.w
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hX : D.X = vecMulVec u e := by
    ext j k
    have := congrFun (D.mulVec_eq (Pi.single k 1)) j
    rw [mulVec_single_one] at this
    rw [show D.X j k = D.X.col k j from rfl, this, vecMulVec_apply]
    simp only [u, e, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  have hφ1 : φ 1 = 1 / 2 := by have := phase_half_angle hc h0 hφ 1; linarith
  have hue : u ⬝ᵥ e = 0 := by
    have : trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = u ⬝ᵥ e := by
      rw [hX, transpose_vecMulVec, trace_smul, trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm e u,
        smul_eq_mul]; ring
    rw [← this, hTT]
  have hskew : (1 / 2 : ℝ) • planeJ u e = (1 / 2 : ℝ) • planeJ e₁ e₂ := by
    have h := hrot
    rw [hX, transpose_vecMulVec] at h
    rw [planeJ, h, hφ1]
  have hJ : planeJ u e = planeJ e₁ e₂ := smul_right_injective _ (by norm_num) hskew
  have huu : u ⬝ᵥ u = 1 := by
    have h := congrArg (fun M => trace (M * M)) hJ
    simp only [trace_planeJ_sq, hue, h₁, h₂, h₁₂, he] at h
    linarith
  have hX0 : D.X ≠ 0 := by
    intro h0'
    have : planeJ e₁ e₂ = 0 := by rw [← hJ, planeJ, ← hX, h0', transpose_zero.symm, ← transpose_vecMulVec, ← hX,
      h0', transpose_zero, sub_zero]
    have h' := congrArg (fun M => trace (M * M)) this
    simp only [trace_planeJ_sq, h₁, h₂, h₁₂, zero_mul, trace_zero] at h'
    norm_num at h'
  have hsym : (1 / 2 : ℝ) • (D.X + D.Xᵀ) = (1 / 2 : ℝ) • (vecMulVec u e + vecMulVec e u) := by
    rw [hX, transpose_vecMulVec]
  have heu : e ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hue
  refine ⟨hX0, ?_, hTT, ?_⟩
  · rw [hsym, transpose_smul, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
  · rw [hsym, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, vmv_mul, vmv_mul, vmv_mul, vmv_mul, he, huu,
      hue, heu]
    simp only [trace_smul, trace_add, trace_vecMulVec, huu, he, smul_eq_mul, zero_smul, trace_zero]
    norm_num


/-- **The static clause of the main theorem**: one modulus, `𝒢 K_e = 3/5`, the unit phase strain of the odd block of a relation and the
unit energy field `I/3` meet the normalizations of the two static readings, and the static laws on every pair of
normalized fields. -/
theorem static_clause {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (C : StaticCell 𝒲) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ E, C.energy E = κ * comparison E) ∧ 9 / κ * (κ / 15) = 3 / 5 ∧
      (∀ (I : Incidence 𝒲) (i : Fin 3) (D : PhaseDisplacement I i) (e₁ e₂ : Fin 3 → ℝ) (φ : ℝ → ℝ), e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 →
        e₁ ⬝ᵥ e₂ = 0 → trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 → Continuous φ → φ 0 = 0 →
        (∀ θ s, circ2 θ s = rotS (φ θ) s) → (1 / 2 : ℝ) • (D.X - D.Xᵀ) = φ 1 • planeJ e₁ e₂ →
        ((1 / 2 : ℝ) • (D.X + D.Xᵀ))ᵀ = (1 / 2 : ℝ) • (D.X + D.Xᵀ) ∧ trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 ∧
          trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ) * ((1 / 2 : ℝ) • (D.X + D.Xᵀ))) = 1 / 2) ∧
      (((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = (1 / 3 : ℝ) • 1 ∧
        traceFree ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ∧ trace ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1) ∧
      ∀ (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ), (Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2) →
        (Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) →
        ∀ Ke KE : ℝ, (∀ q : ℝ, C.energy (q • Ssh) = Ke * q ^ 2) → (∀ q : ℝ, C.energy (q • Svol) = KE * q ^ 2) →
          ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ), (Bᵀ * B).PosDef →
            (∀ J : n → ℝ, IsLeast (Set.range fun u : n → ℝ => KE / 2 * (u ⬝ᵥ (Bᵀ * B) *ᵥ u) - J ⬝ᵥ u)
              (forceMin (Bᵀ * B) KE J)) ∧
            (∀ J : n → ℝ, IsLeast ((fun D : m → ℝ => Ke / 2 * (D ⬝ᵥ D)) '' {D | Bᵀ *ᵥ D = J})
              (fluxMin (Bᵀ * B) Ke J)) ∧
            ∀ 𝒢 Kc : ℝ, StaticLaws B KE Ke 𝒢 Kc ↔ 𝒢 = 9 / κ ∧ Kc = κ / 15 := by
  obtain ⟨κ, hκ, hE, h35, hall⟩ := static_product h𝒲 C
  obtain ⟨-, hE1, hE2⟩ := unit_energy_volume (t := 1 / 3)
    (by simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; norm_num)
  refine ⟨κ, hκ, hE, h35, fun I i D e₁ e₂ φ h₁ h₂ h₁₂ hTT hc h0 hφ hrot =>
    (unit_phase_shear_plane D.toOddBlock.toLink h₁ h₂ h₁₂ hTT hc h0 hφ hrot).2, ⟨by rw [transpose_smul, transpose_one], hE1, hE2⟩, hall⟩


/-- the hypotheses of `unit_phase_shear_plane` are met: the simple shear `e₁ ⊗ e₂` carried by the odd block of the
relation `2` in the plane `(e₁, e₂)`, with the frame rotation `φ(θ) = θ/2` -/
theorem unit_phase_shear_plane_nonvacuous :
    ∃ D : OddBlockDisplacement 1, trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 ∧
      (1 / 2 : ℝ) • (D.X - D.Xᵀ) = (fun θ : ℝ => θ / 2) 1 • planeJ (Pi.single 0 1) (Pi.single 1 1) := by
  refine ⟨⟨vecMulVec (Pi.single 0 1) (Pi.single 1 1), fun c => ?_⟩, ?_, ?_⟩
  · ext k
    simp only [mulVec, vecMulVec_apply, dotProduct, Fin.sum_univ_three, Pi.neg_apply, cellPos,
      QEG.Gravity.Alpha.flipAt, Function.update_apply]
    fin_cases k <;> simp <;> cases c 1 <;> norm_num
  · simp [trace_vecMulVec]
  · simp only [planeJ, transpose_vecMulVec]


/-- the hypotheses of the static clause are met for every incidence: the phase source of the relation `2`, carried by
the simple shear `e₁ ⊗ e₂` in the plane `(e₁, e₂)` -/
theorem phase_displacement_nonvacuous {𝒲 : World} (I : Incidence 𝒲) :
    ∃ D : PhaseDisplacement I 1, trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 ∧
      (1 / 2 : ℝ) • (D.X - D.Xᵀ) = (fun θ : ℝ => θ / 2) 1 • planeJ (Pi.single 0 1) (Pi.single 1 1) := by
  have hk := I.positive 1
  refine ⟨⟨fun c => if c 1 then 0 else 1, (-1 / (2 * I.κ 1)) • Pi.single 0 1,
    vecMulVec (Pi.single 0 1) (Pi.single 1 1), fun c => ?_⟩, ?_, ?_⟩
  · ext k
    simp only [mulVec, vecMulVec_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, cellPos,
      relationTerm, QEG.Gravity.Alpha.flipAt, Function.update_apply]
    fin_cases k <;> simp <;> cases c 1 <;> field_simp <;> norm_num
  · simp [trace_vecMulVec]
  · simp only [planeJ, transpose_vecMulVec]


/-! ### the unit fields and the exchange Gram of Paper III -/

/-- **The two unit fields on the exchange form** (Paper III, `exchange_quadratic_form`, `unit_shear`, `unit_volume`,
`modal_reciprocity`): every strain with the normalizations of `unit_phase_shear_plane` has the exchange value `1/15`,
the unit energy field `I/3` has `1/9`, and their quotient is `3/5`. -/
theorem exchange_unit_fields {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sᵀ = S) (h0 : trace S = 0)
    (h2 : trace (S * S) = 1 / 2) :
    (S.trace ^ 2 + 2 * ∑ a, ∑ b, S a b ^ 2) / 15 = 1 / 15 ∧
      (((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace ^ 2 +
        2 * ∑ a, ∑ b, ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b ^ 2) / 15 = 1 / 9 ∧
      ((1 : ℝ) / 15) / (1 / 9) = 3 / 5 := by
  have hsq : ∑ a, ∑ b, S a b ^ 2 = trace (S * S) := by
    simp only [trace, diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : S b a = S a b := by rw [← transpose_apply S a b, hS]
    rw [sq, this]
  refine ⟨by rw [hsq, h0, h2]; norm_num, ?_, QEG.PaperIII.shape_moment⟩
  have e : (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e]; exact QEG.PaperIII.unit_volume.2

/-- the unit fields of Paper III's exchange Gram are the derived ones: the shear `½(e₁e₂ᵀ + e₂e₁ᵀ)` is the strain of the
phase displacement of `phase_displacement_nonvacuous`, and `I/3` is `unit_energy_volume` -/
theorem exchange_unit_matrices :
    (1 / 2 : ℝ) • (vecMulVec (Pi.single 0 1) (Pi.single 1 1) + (vecMulVec (Pi.single 0 1) (Pi.single 1 1))ᵀ) =
        (!![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]


/-- **The storage number is Paper III's storage residue** (`QEG.PaperIII.storage_residue`): the factor `12π/5` of
`storage_number` is `(3/5)/(1/(4π))`, the uniform-ball fraction over the normalized Green coefficient. -/
theorem storage_number_residue {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StorageCell 𝒲) {R κ : ℝ} (hR : 0 < R)
    (hκ : 0 < κ) (hD : S.D = Metric.ball 0 R) :
    S.work κ R = (3 / 5 : ℝ) / (1 / (4 * Real.pi)) * (κ * (S.enclosed R / (4 * Real.pi * κ)) ^ 2 / R) := by
  rw [QEG.PaperIII.storage_residue]; exact storage_number h𝒲 S hR hκ hD


/-- **The record splits on Paper III's trace–shear decomposition** (`QEG.PaperIII.trace_shear_split`,
`trace_shear_norm`): the shear of `recordQ` is the traceless part of `Sym²(ℝ³) = 𝟏 ⊕ 𝟓`, and for a symmetric strain
`tr E² = (tr E)²/3 + tr S²`. -/
theorem recordQ_trace_shear (E : Matrix (Fin 3) (Fin 3) ℝ) :
    E = (E.trace / 3) • 1 + traceFree E ∧ (traceFree E).trace = 0 ∧
      recordQ 1 E = trace E ^ 2 + trace (traceFree E * (traceFree E)ᵀ) ∧
      (E * E).trace = E.trace ^ 2 / 3 + (traceFree E * traceFree E).trace := by
  obtain ⟨h1, h2, -⟩ := QEG.PaperIII.trace_shear_split E
  exact ⟨h1, h2, recordQ_eq E, QEG.PaperIII.trace_shear_norm E⟩


/-- the corner of the cell with vertex number `v` in the order of Paper III's cochains (`v = c₀ + 2c₁ + 4c₂`) -/
def vertexBits (v : Fin 8) : Fin 3 → Bool := fun j => Nat.testBit v j

/-- **Paper III's vertex spectrum is the spectrum of the atlas** (`QEG.PaperIII.Cube.vertex_spectrum`, `atlas_spectrum`):
in the vertex order, Paper III's Walsh vectors are the characters `walsh σ` of the cell and its eigenvalues are
`2|σ|`, the eigenvalues of the atlas in the unit `κ = 1`. -/
theorem walshVec_eq (k v : Fin 8) :
    (QEG.PaperIII.Cube.walshVec k v : ℝ) = QEG.Gravity.Alpha.walsh (vertexBits k) (vertexBits v) ∧
      (QEG.PaperIII.Cube.walshEig k : ℝ) = 2 * (QEG.Gravity.Alpha.wt (vertexBits k) : ℝ) := by
  fin_cases k <;> fin_cases v <;>
    simp (config := {decide := true}) [QEG.PaperIII.Cube.walshVec, QEG.PaperIII.Cube.walshEig, QEG.Gravity.Alpha.walsh, QEG.Gravity.Alpha.wt, vertexBits,
      Fin.prod_univ_three, Fin.sum_univ_three] <;> norm_num

end QEG.Unification.Chain
