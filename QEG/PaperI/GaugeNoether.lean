module

public import QEG.PaperI.SymplecticField

/-!
# Paper I, Proposition «Covariant symplectic structure»: the relabellings are degeneracy directions

A linearized relabelling `h_ξ^b = Σ G^ρ_{bc} ∂_ρ ξ^c` of a smooth compactly supported `ξ` solves the
linearized equation whenever the symbols satisfy the Noether identity `K(k) · G(k) = 0`, i.e. the cubic
form `Σ C^{μν}_{ab} G^ρ_{bc} k_μ k_ν k_ρ` vanishes identically (`gauge_solves`): by polarization the
symmetrized coefficients vanish (`cubic_symm_zero`), and third derivatives are symmetric. A
relabelling of compact support vanishes at late times, so it is a degeneracy direction of `Ω` on
every slice (`gauge_degenerate`, from `omega_late_vanishing`).
-/

@[expose] public section

namespace QEG.PaperI.Symplectic

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Polarization of a cubic form -/

section Cubic

variable {ι : Type*} [Fintype ι]

/-- The trilinear form of coefficients `W`. -/
def tri (W : ι → ι → ι → ℝ) (u v w : ι → ℝ) : ℝ := ∑ i, ∑ j, ∑ l, W i j l * u i * v j * w l

theorem tri_add1 (W : ι → ι → ι → ℝ) (u u' v w : ι → ℝ) :
    tri W (u + u') v w = tri W u v w + tri W u' v w := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem tri_add2 (W : ι → ι → ι → ℝ) (u v v' w : ι → ℝ) :
    tri W u (v + v') w = tri W u v w + tri W u v' w := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem tri_add3 (W : ι → ι → ι → ℝ) (u v w w' : ι → ℝ) :
    tri W u v (w + w') = tri W u v w + tri W u v w' := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- **Polarization**: the sum of `W` over the six orderings of `(u, v, w)` is a combination of
values of the cubic form `k ↦ W(k, k, k)`. -/
theorem polarization3 (W : ι → ι → ι → ℝ) (u v w : ι → ℝ) :
    tri W u v w + tri W u w v + tri W v u w + tri W v w u + tri W w u v + tri W w v u =
      tri W (u + v + w) (u + v + w) (u + v + w) - tri W (u + v) (u + v) (u + v) -
        tri W (u + w) (u + w) (u + w) - tri W (v + w) (v + w) (v + w) + tri W u u u +
          tri W v v v + tri W w w w := by
  simp only [tri_add1, tri_add2, tri_add3]
  ring

variable [DecidableEq ι]

theorem tri_single (W : ι → ι → ι → ℝ) (i j l : ι) :
    tri W (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) = W i j l := by
  simp [tri, Pi.single_apply]

/-- **A vanishing cubic form has vanishing symmetrization.** -/
theorem cubic_symm_zero (W : ι → ι → ι → ℝ) (h : ∀ k, tri W k k k = 0) (i j l : ι) :
    W i j l + W i l j + W j i l + W j l i + W l i j + W l j i = 0 := by
  have := polarization3 W (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)
  simp only [tri_single, h, sub_zero, add_zero] at this
  linarith

/-- **Contraction with a symmetric tensor.** If the cubic form of `W` vanishes and `T` is symmetric
in its three indices, `Σ W T = 0`. -/
theorem cubic_contract_symm (W : ι → ι → ι → ℝ) (h : ∀ k, tri W k k k = 0) (T : ι → ι → ι → ℝ)
    (hT12 : ∀ i j l, T i j l = T j i l) (hT23 : ∀ i j l, T i j l = T i l j) :
    ∑ i, ∑ j, ∑ l, W i j l * T i j l = 0 := by
  have hsum : ∑ i, ∑ j, ∑ l,
      (W i j l + W i l j + W j i l + W j l i + W l i j + W l j i) * T i j l = 0 := by
    simp [cubic_symm_zero W h]
  -- each ordering contributes the same contraction
  have hp1 : ∑ i, ∑ j, ∑ l, W i l j * T i j l = ∑ i, ∑ j, ∑ l, W i j l * T i j l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hT23]
  have hp2 : ∑ i, ∑ j, ∑ l, W j i l * T i j l = ∑ i, ∑ j, ∑ l, W i j l * T i j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [hT12]
  have hT13 : ∀ i j l, T i j l = T l j i := fun i j l => by
    rw [hT12, hT23, hT12]
  have hp3 : ∑ i, ∑ j, ∑ l, W l j i * T i j l = ∑ i, ∑ j, ∑ l, W i j l * T i j l := by
    calc ∑ i, ∑ j, ∑ l, W l j i * T i j l = ∑ i, ∑ l, ∑ j, W l j i * T i j l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, W l j i * T i j l := Finset.sum_comm
      _ = ∑ l, ∑ j, ∑ i, W l j i * T i j l :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [hT13]
  have hp4 : ∑ i, ∑ j, ∑ l, W j l i * T i j l = ∑ i, ∑ j, ∑ l, W i j l * T i j l := by
    calc ∑ i, ∑ j, ∑ l, W j l i * T i j l = ∑ j, ∑ i, ∑ l, W j l i * T i j l := Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ i, W j l i * T i j l := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun i _ => by rw [hT12, hT23]
  have hp5 : ∑ i, ∑ j, ∑ l, W l i j * T i j l = ∑ i, ∑ j, ∑ l, W i j l * T i j l := by
    calc ∑ i, ∑ j, ∑ l, W l i j * T i j l = ∑ i, ∑ l, ∑ j, W l i j * T i j l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, W l i j * T i j l := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by rw [hT23, hT12]
  have hsplit : ∑ i, ∑ j, ∑ l,
      (W i j l + W i l j + W j i l + W j l i + W l i j + W l j i) * T i j l =
        ∑ i, ∑ j, ∑ l, W i j l * T i j l + ∑ i, ∑ j, ∑ l, W i l j * T i j l +
          ∑ i, ∑ j, ∑ l, W j i l * T i j l + ∑ i, ∑ j, ∑ l, W j l i * T i j l +
            ∑ i, ∑ j, ∑ l, W l i j * T i j l + ∑ i, ∑ j, ∑ l, W l j i * T i j l := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsplit, hp1, hp2, hp3, hp4, hp5] at hsum
  linarith

end Cubic

/-! ## Linearized relabellings solve the linearized equation -/

variable {m r : ℕ}

/-- Third derivatives `∂_μ∂_ν∂_ρ ξ`. -/
noncomputable def d3 (ξ : ST → Fin r → ℝ) (μ ν ρ : Fin 4) (p : ST) : Fin r → ℝ :=
  fderiv ℝ (fun q => d2 ξ ν ρ q) p (dirv μ)

/-- The linearized relabelling `h_ξ^b = Σ G^ρ_{bc} ∂_ρ ξ^c`. -/
noncomputable def gaugeF (G : Fin 4 → Fin m → Fin r → ℝ) (ξ : ST → Fin r → ℝ) (p : ST) :
    Fin m → ℝ :=
  fun b => ∑ ρ, ∑ c, G ρ b c * d1 ξ ρ p c

theorem d1_smooth {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (ρ : Fin 4) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q => fderiv ℝ ξ q (dirv ρ) :=
  (hξ.fderiv_right (by simp)).clm_apply contDiff_const

theorem d2_smooth {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (ν ρ : Fin 4) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q => d2 ξ ν ρ q :=
  ((d1_smooth hξ ρ).fderiv_right (by simp)).clm_apply contDiff_const

theorem d2_eq_fderiv2 {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (ν ρ : Fin 4) (q : ST) : d2 ξ ν ρ q = fderiv ℝ (fderiv ℝ ξ) q (dirv ν) (dirv ρ) := by
  unfold d2
  have hd : DifferentiableAt ℝ (fderiv ℝ ξ) q :=
    ((hξ.fderiv_right (m := 1) (by norm_cast)).differentiable (by norm_num)) q
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem d2_symm {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (ν ρ : Fin 4)
    (q : ST) : d2 ξ ν ρ q = d2 ξ ρ ν q := by
  rw [d2_eq_fderiv2 hξ, d2_eq_fderiv2 hξ]
  exact (hξ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem d3_symm23 {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (μ ν ρ : Fin 4) (p : ST) : d3 ξ μ ν ρ p = d3 ξ μ ρ ν p := by
  unfold d3
  rw [show (fun q => d2 ξ ν ρ q) = fun q => d2 ξ ρ ν q from funext fun q => d2_symm hξ ν ρ q]

theorem d3_symm12 {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (μ ν ρ : Fin 4) (p : ST) : d3 ξ μ ν ρ p = d3 ξ ν μ ρ p := by
  -- `d3 ξ μ ν ρ = d2 ψ μ ν` with `ψ = ∂_ρ ξ`
  have hψ := d1_smooth hξ ρ
  have e : ∀ α β, d3 ξ α β ρ p = d2 (fun q => fderiv ℝ ξ q (dirv ρ)) α β p := fun α β => rfl
  rw [e, e, d2_symm hψ]

theorem fderiv_comp_apply {n : ℕ} {F : ST → Fin n → ℝ} {q : ST} (hF : DifferentiableAt ℝ F q)
    (v : ST) (b : Fin n) : fderiv ℝ F q v b = fderiv ℝ (fun q => F q b) q v := by
  have := ((pr b).hasFDerivAt.comp q hF.hasFDerivAt).fderiv
  exact (congrArg (fun L => L v) this).symm

/-- Derivative of a combination `Σ G (∂f)` of smooth functions. -/
theorem fderiv_comb (A : Fin 4 → Fin r → ℝ) (f : Fin 4 → ST → Fin r → ℝ)
    (hf : ∀ ρ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ρ)) (q v : ST) :
    fderiv ℝ (fun q => ∑ ρ, ∑ c, A ρ c * f ρ q c) q v =
      ∑ ρ, ∑ c, A ρ c * fderiv ℝ (f ρ) q v c := by
  have hd : ∀ ρ c, DifferentiableAt ℝ (fun q => f ρ q c) q := fun ρ c =>
    (contDiff_pi.1 (hf ρ) c).differentiable (by simp) q
  have hs : HasFDerivAt (fun q => ∑ ρ, ∑ c, A ρ c * f ρ q c)
      (∑ ρ, ∑ c, A ρ c • fderiv ℝ (fun q => f ρ q c) q) q :=
    HasFDerivAt.fun_sum fun ρ _ => HasFDerivAt.fun_sum fun c _ =>
      (hd ρ c).hasFDerivAt.const_mul (A ρ c)
  rw [hs.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun c _ => ?_
  rw [fderiv_comp_apply ((hf ρ).differentiable (by simp) q)]

theorem gaugeF_d1 (G : Fin 4 → Fin m → Fin r → ℝ) {ξ : ST → Fin r → ℝ}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (ν : Fin 4) (q : ST) (b : Fin m) :
    d1 (gaugeF G ξ) ν q b = ∑ ρ, ∑ c, G ρ b c * d2 ξ ν ρ q c := by
  have hg : Differentiable ℝ (gaugeF G ξ) := by
    refine differentiable_pi.2 fun b => ?_
    unfold gaugeF
    exact Differentiable.fun_sum fun ρ _ => Differentiable.fun_sum fun c _ =>
      ((contDiff_pi.1 (d1_smooth hξ ρ) c).differentiable (by simp)).const_mul _
  unfold d1
  rw [fderiv_comp_apply (hg q)]
  exact fderiv_comb (fun ρ c => G ρ b c) (fun ρ q => fderiv ℝ ξ q (dirv ρ)) (d1_smooth hξ) q (dirv ν)

theorem gaugeF_d2 (G : Fin 4 → Fin m → Fin r → ℝ) {ξ : ST → Fin r → ℝ}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (μ ν : Fin 4) (p : ST) (b : Fin m) :
    d2 (gaugeF G ξ) μ ν p b = ∑ ρ, ∑ c, G ρ b c * d3 ξ μ ν ρ p c := by
  have heq : (fun q => fderiv ℝ (gaugeF G ξ) q (dirv ν)) =
      fun q b => ∑ ρ, ∑ c, G ρ b c * d2 ξ ν ρ q c := by
    funext q b; exact gaugeF_d1 G hξ ν q b
  have hd : DifferentiableAt ℝ (fun q (b : Fin m) => ∑ ρ, ∑ c, G ρ b c * d2 ξ ν ρ q c) p := by
    refine differentiableAt_pi.2 fun b => ?_
    exact (Differentiable.fun_sum fun ρ _ => Differentiable.fun_sum fun c _ =>
      ((contDiff_pi.1 (d2_smooth hξ ν ρ) c).differentiable (by simp)).const_mul _) p
  unfold d2
  rw [heq, fderiv_comp_apply hd]
  exact fderiv_comb (fun ρ c => G ρ b c) (fun ρ q => d2 ξ ν ρ q) (fun ρ => d2_smooth hξ ν ρ) p
    (dirv μ)

/-- **Noether identity on fields.** If the cubic forms `Σ_b C^{μν}_{ab} G^ρ_{bc} k_μ k_ν k_ρ` vanish
(the symbol identity `K(k)·G(k) = 0`), every linearized relabelling solves the linearized equation. -/
theorem gauge_solves (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) (G : Fin 4 → Fin m → Fin r → ℝ)
    (hcub : ∀ a c, ∀ k : Fin 4 → ℝ, tri (fun μ ν ρ => ∑ b, C μ ν a b * G ρ b c) k k k = 0)
    {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (p : ST) (a : Fin m) :
    euler C (fun μ ν => d2 (gaugeF G ξ) μ ν p) a = 0 := by
  unfold euler
  simp only [gaugeF_d2 G hξ]
  rw [neg_eq_zero]
  have key : ∀ c, ∑ μ, ∑ ν, ∑ ρ, (∑ b, C μ ν a b * G ρ b c) * d3 ξ μ ν ρ p c = 0 := fun c =>
    cubic_contract_symm _ (hcub a c) (fun μ ν ρ => d3 ξ μ ν ρ p c)
      (fun i j l => by rw [d3_symm12 hξ]) (fun i j l => by rw [d3_symm23 hξ])
  set f : Fin 4 → Fin 4 → Fin m → Fin 4 → Fin r → ℝ :=
    fun μ ν b ρ c => C μ ν a b * (G ρ b c * d3 ξ μ ν ρ p c)
  have hL : ∑ μ, ∑ ν, ∑ b, C μ ν a b * ∑ ρ, ∑ c, G ρ b c * d3 ξ μ ν ρ p c =
      ∑ μ, ∑ ν, ∑ b, ∑ ρ, ∑ c, f μ ν b ρ c := by
    simp only [f, Finset.mul_sum]
  rw [hL]
  calc ∑ μ, ∑ ν, ∑ b, ∑ ρ, ∑ c, f μ ν b ρ c
      = ∑ μ, ∑ ν, ∑ ρ, ∑ b, ∑ c, f μ ν b ρ c :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    _ = ∑ μ, ∑ ν, ∑ ρ, ∑ c, ∑ b, f μ ν b ρ c :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    _ = ∑ μ, ∑ ν, ∑ c, ∑ ρ, ∑ b, f μ ν b ρ c :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    _ = ∑ μ, ∑ c, ∑ ν, ∑ ρ, ∑ b, f μ ν b ρ c :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ c, ∑ μ, ∑ ν, ∑ ρ, ∑ b, f μ ν b ρ c := Finset.sum_comm
    _ = ∑ c, ∑ μ, ∑ ν, ∑ ρ, (∑ b, C μ ν a b * G ρ b c) * d3 ξ μ ν ρ p c := by
        simp only [f, Finset.sum_mul, mul_assoc]
    _ = 0 := by simp [key]

/-- **The linearized relabellings are degeneracy directions of `Ω`.** Under the Noether identity, for
`ξ` smooth with compact support in spacetime and every spatially compact solution `h`,
`Ω(h, h_ξ) = 0` on every slice. -/
theorem gauge_degenerate (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ)
    (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) (G : Fin 4 → Fin m → Fin r → ℝ)
    (hcub : ∀ a c, ∀ k : Fin 4 → ℝ, tri (fun μ ν ρ => ∑ b, C μ ν a b * G ρ b c) k k k = 0)
    {h : ST → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    (hs : ∀ p a, euler C (fun μ ν => d2 h μ ν p) a = 0) (K : Set E3) (hK : IsCompact K)
    (hKh : ∀ t x, x ∉ K → h (t, x) = 0)
    {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (T : ℝ)
    (hξK : ∀ t x, x ∉ K → ∀ᶠ q in nhds ((t, x) : ST), ξ q = 0)
    (hξT : ∀ t x, T ≤ t → ∀ᶠ q in nhds ((t, x) : ST), ξ q = 0) :
    ∀ t, ∫ x, curr C h (gaugeF G ξ) 0 (t, x) = 0 := by
  have hvan : ∀ p : ST, (∀ᶠ q in nhds p, ξ q = 0) → gaugeF G ξ p = 0 := by
    intro p hp
    funext b
    have hd : ∀ ρ, d1 ξ ρ p = 0 := by
      intro ρ
      have hp' : ξ =ᶠ[nhds p] fun _ => 0 := hp
      simp only [d1, hp'.fderiv_eq]
      simp
    simp [gaugeF, hd]
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeF G ξ) := by
    refine contDiff_pi.2 fun b => ?_
    unfold gaugeF
    exact ContDiff.sum fun ρ _ => ContDiff.sum fun c _ =>
      contDiff_const.mul (contDiff_pi.1 (d1_smooth hξ ρ) c)
  exact omega_late_vanishing C hC hh (hgs.of_le (by simp)) hs (gauge_solves C G hcub hξ) K hK hKh
    (fun t x hx => hvan _ (hξK t x hx)) T (fun t x ht => hvan _ (hξT t x ht))

end QEG.PaperI.Symplectic
