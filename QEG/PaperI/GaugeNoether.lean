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
    (hs : ∀ p a, euler C (fun μ ν => d2 h μ ν p) a = 0) (K : ℝ → Set E3) (hK : ∀ τ, IsCompact (K τ))
    (hKh : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h (t, x) = 0)
    {ξ : ST → Fin r → ℝ} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (T : ℝ)
    (hξK : ∀ τ t x, |t| ≤ τ → x ∉ K τ → ∀ᶠ q in nhds ((t, x) : ST), ξ q = 0)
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
    (fun τ t x hτ hx => hvan _ (hξK τ t x hτ hx)) T (fun t x ht => hvan _ (hξT t x ht))

/-! ## Gauge invariance of `Ω` -/

theorem d1_add {h g : ST → Fin m → ℝ} {p : ST} (hh : DifferentiableAt ℝ h p)
    (hg : DifferentiableAt ℝ g p) (ν : Fin 4) : d1 (h + g) ν p = d1 h ν p + d1 g ν p := by
  simp only [d1]; rw [fderiv_add hh hg]; rfl

theorem curr_add_left (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) {h g k : ST → Fin m → ℝ} {p : ST}
    (hh : DifferentiableAt ℝ h p) (hg : DifferentiableAt ℝ g p) (μ : Fin 4) :
    curr C (h + g) k μ p = curr C h k μ p + curr C g k μ p := by
  simp only [curr, theta, d1_add hh hg, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem curr_antisymm (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) (h k : ST → Fin m → ℝ) (μ : Fin 4)
    (p : ST) : curr C h k μ p = -curr C k h μ p := by
  simp only [curr]; ring

/-- **`Ω` is invariant under compactly supported relabellings of both arguments**: it depends
only on the classes of the solutions modulo linearized relabellings (the reduced space). -/
theorem omega_gauge_invariant (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ)
    (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) (G : Fin 4 → Fin m → Fin r → ℝ)
    (hcub : ∀ a c, ∀ k : Fin 4 → ℝ, tri (fun μ ν ρ => ∑ b, C μ ν a b * G ρ b c) k k k = 0)
    {h₁ h₂ : ST → Fin m → ℝ} (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (hs₁ : ∀ p a, euler C (fun μ ν => d2 h₁ μ ν p) a = 0)
    (hs₂ : ∀ p a, euler C (fun μ ν => d2 h₂ μ ν p) a = 0) (K : ℝ → Set E3) (hK : ∀ τ, IsCompact (K τ))
    (hK₁ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h₁ (t, x) = 0) (hK₂ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h₂ (t, x) = 0)
    {ξ₁ ξ₂ : ST → Fin r → ℝ} (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁)
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (T : ℝ)
    (hξK₁ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → ∀ᶠ q in nhds ((t, x) : ST), ξ₁ q = 0)
    (hξK₂ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → ∀ᶠ q in nhds ((t, x) : ST), ξ₂ q = 0)
    (hξT₁ : ∀ t x, T ≤ t → ∀ᶠ q in nhds ((t, x) : ST), ξ₁ q = 0)
    (hξT₂ : ∀ t x, T ≤ t → ∀ᶠ q in nhds ((t, x) : ST), ξ₂ q = 0) (t : ℝ) :
    ∫ x, curr C (h₁ + gaugeF G ξ₁) (h₂ + gaugeF G ξ₂) 0 (t, x) = ∫ x, curr C h₁ h₂ 0 (t, x) := by
  have hgs : ∀ {ξ : ST → Fin r → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeF G ξ) := by
    intro ξ hξ
    refine contDiff_pi.2 fun b => ?_
    unfold gaugeF
    exact ContDiff.sum fun ρ _ => ContDiff.sum fun c _ =>
      contDiff_const.mul (contDiff_pi.1 (d1_smooth hξ ρ) c)
  have hvan : ∀ {ξ : ST → Fin r → ℝ} (p : ST), (∀ᶠ q in nhds p, ξ q = 0) → gaugeF G ξ p = 0 := by
    intro ξ p hp
    funext b
    have hd : ∀ ρ, d1 ξ ρ p = 0 := by
      intro ρ
      have hp' : ξ =ᶠ[nhds p] fun _ => 0 := hp
      simp only [d1, hp'.fderiv_eq]
      simp
    simp [gaugeF, hd]
  have hdiff : ∀ {f : ST → Fin m → ℝ}, ContDiff ℝ 2 f → ∀ p, DifferentiableAt ℝ f p :=
    fun hf p => hf.differentiable (by norm_num) p
  have hg₁ : ContDiff ℝ 2 (gaugeF G ξ₁) := (hgs hξ₁).of_le (by norm_cast)
  have hg₂ : ContDiff ℝ 2 (gaugeF G ξ₂) := (hgs hξ₂).of_le (by norm_cast)
  -- expand bilinearly
  have hexp : ∀ x, curr C (h₁ + gaugeF G ξ₁) (h₂ + gaugeF G ξ₂) 0 (t, x) =
      curr C h₁ h₂ 0 (t, x) + curr C h₁ (gaugeF G ξ₂) 0 (t, x) -
        curr C h₂ (gaugeF G ξ₁) 0 (t, x) - curr C (gaugeF G ξ₂) (gaugeF G ξ₁) 0 (t, x) := by
    intro x
    rw [curr_add_left C (hdiff hh₁ _) (hdiff hg₁ _), curr_antisymm C h₁,
      curr_add_left C (hdiff hh₂ _) (hdiff hg₂ _), curr_antisymm C (gaugeF G ξ₁),
      curr_add_left C (hdiff hh₂ _) (hdiff hg₂ _)]
    simp only [curr]
    ring
  -- the three gauge terms have zero slice integral
  have z1 := gauge_degenerate C hC G hcub hh₁ hs₁ K hK hK₁ hξ₂ T hξK₂ hξT₂ t
  have z2 := gauge_degenerate C hC G hcub hh₂ hs₂ K hK hK₂ hξ₁ T hξK₁ hξT₁ t
  have z3 := gauge_degenerate C hC G hcub hg₂ (gauge_solves C G hcub hξ₂) K hK
    (fun τ t x hτ hx => hvan _ (hξK₂ τ t x hτ hx)) hξ₁ T hξK₁ hξT₁ t
  -- integrability of each term (continuous, compactly supported in space)
  have hint : ∀ {f g : ST → Fin m → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      (∀ τ t x, |t| ≤ τ → x ∉ K τ → f (t, x) = 0) → (∀ τ t x, |t| ≤ τ → x ∉ K τ → g (t, x) = 0) →
      MeasureTheory.Integrable fun x : E3 => curr C f g 0 (t, x) := by
    intro f g hf hg hfK hgK
    have hc : Continuous fun x : E3 => curr C f g 0 (t, x) :=
      (curr_contDiff C hf hg 0).continuous.comp (continuous_const.prodMk continuous_id)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (hK |t|) fun x hx => ?_)
    simp [curr, theta, hfK |t| t x le_rfl hx, hgK |t| t x le_rfl hx]
  have hg₁K : ∀ τ t x, |t| ≤ τ → x ∉ K τ → gaugeF G ξ₁ (t, x) = 0 := fun τ t x hτ hx => hvan _ (hξK₁ τ t x hτ hx)
  have hg₂K : ∀ τ t x, |t| ≤ τ → x ∉ K τ → gaugeF G ξ₂ (t, x) = 0 := fun τ t x hτ hx => hvan _ (hξK₂ τ t x hτ hx)
  simp_rw [hexp]
  rw [MeasureTheory.integral_sub, MeasureTheory.integral_sub, MeasureTheory.integral_add,
    z1, z2, z3]
  · ring
  · exact hint hh₁ hh₂ hK₁ hK₂
  · exact hint hh₁ hg₂ hK₁ hg₂K
  · exact (hint hh₁ hh₂ hK₁ hK₂).add (hint hh₁ hg₂ hK₁ hg₂K)
  · exact hint hh₂ hg₁ hK₂ hg₁K
  · exact ((hint hh₁ hh₂ hK₁ hK₂).add (hint hh₁ hg₂ hK₁ hg₂K)).sub (hint hh₂ hg₁ hK₂ hg₁K)
  · exact hint hg₂ hg₁ hg₂K hg₁K

/-! ## Independence of the representative of `Θ` -/

/-- **`Ω` depends only on the symbol.** Two symmetric coefficient arrays with the same symbol
`Σ C^{μν}_{ab} k_μ k_ν` differ by a `D` antisymmetric in `(μ, ν)` and in `(a, b)`; the difference of
the time components of the symplectic currents is a spatial divergence `∂_i(D^{0i}_{ab} h₁^b h₂^a)`,
whose integral over a slice vanishes for spatially compact fields (Iyer–Wald). -/
theorem omega_representative_independent (C C' : Fin 4 → Fin 4 → Fin m → Fin m → ℝ)
    (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) (hC' : ∀ μ ν a b, C' μ ν a b = C' ν μ b a)
    (hsym : ∀ a b (k : Fin 4 → ℝ), ∑ μ, ∑ ν, C μ ν a b * k μ * k ν = ∑ μ, ∑ ν, C' μ ν a b * k μ * k ν)
    {h₁ h₂ : ST → Fin m → ℝ} (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂) (K : ℝ → Set E3) (hK : ∀ τ, IsCompact (K τ)) (hK₁ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h₁ (t, x) = 0) (hK₂ : ∀ τ t x, |t| ≤ τ → x ∉ K τ → h₂ (t, x) = 0)
    (t : ℝ) :
    ∫ x, curr C' h₁ h₂ 0 (t, x) = ∫ x, curr C h₁ h₂ 0 (t, x) := by
  classical
  set D := fun μ ν a b => C' μ ν a b - C μ ν a b
  -- `D` is antisymmetric in `(μ, ν)`: its symbol vanishes
  have hD0 : ∀ a b (k : Fin 4 → ℝ), ∑ μ, ∑ ν, D μ ν a b * k μ * k ν = 0 := by
    intro a b k
    have := hsym a b k
    simp only [D, sub_mul, Finset.sum_sub_distrib]; linarith
  have hDanti : ∀ μ ν a b, D μ ν a b = -D ν μ a b := by
    intro μ ν a b
    have h := tri_single (ι := Fin 4) (fun i j _ => D i j a b) μ ν ν
    -- the quadratic form vanishes, so its polarization does
    have hq : ∀ k : Fin 4 → ℝ, ∑ i, ∑ j, D i j a b * k i * k j = 0 := hD0 a b
    have e1 := hq (Pi.single μ 1 + Pi.single ν 1)
    have e2 := hq (Pi.single μ 1)
    have e3 := hq (Pi.single ν 1)
    simp only [Pi.add_apply, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e1 e2 e3
    linarith
  have hDab : ∀ μ ν a b, D μ ν a b = -D μ ν b a := by
    intro μ ν a b
    have h1 : D μ ν a b = D ν μ b a := by simp only [D, hC, hC']
    rw [h1, hDanti ν μ b a]
  have hD00 : ∀ a b, D 0 0 a b = 0 := fun a b => by
    have := hDanti 0 0 a b; linarith
  -- the difference of the currents is a spatial divergence
  set Y : Fin 3 → ST → ℝ := fun i p => ∑ a, ∑ b, D 0 i.succ a b * h₁ p b * h₂ p a
  have hdiff : ∀ p, curr C' h₁ h₂ 0 p - curr C h₁ h₂ 0 p =
      ∑ i, fderiv ℝ (Y i) p (dirv i.succ) := by
    intro p
    have hd₁ := hh₁.differentiable (by norm_num) p
    have hd₂ := hh₂.differentiable (by norm_num) p
    have hY : ∀ i, fderiv ℝ (Y i) p (dirv i.succ) =
        ∑ a, ∑ b, D 0 i.succ a b * (d1 h₁ i.succ p b * h₂ p a + h₁ p b * d1 h₂ i.succ p a) := by
      intro i
      have hs : HasFDerivAt (Y i) (∑ a, ∑ b, D 0 i.succ a b •
          (h₁ p b • (pr a).comp (fderiv ℝ h₂ p) + h₂ p a • (pr b).comp (fderiv ℝ h₁ p))) p := by
        refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
        have := ((hasFDerivAt_comp (hh₁.differentiable (by norm_num)) b p).mul
          (hasFDerivAt_comp (hh₂.differentiable (by norm_num)) a p)).const_mul (D 0 i.succ a b)
        simpa [mul_assoc] using this
      rw [hs.fderiv]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.proj_apply, pr, smul_eq_mul, d1]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hY]
    -- expand the currents
    have hexp : curr C' h₁ h₂ 0 p - curr C h₁ h₂ 0 p =
        ∑ ν, ∑ a, ∑ b, D 0 ν a b * (d1 h₁ ν p b * h₂ p a - d1 h₂ ν p b * h₁ p a) := by
      simp only [curr, theta, D]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hexp, Fin.sum_univ_succ]
    simp only [hD00, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- `D^{0i}_{ab} (∂h₁^b h₂^a − ∂h₂^b h₁^a) = D^{0i}_{ab} (∂h₁^b h₂^a + h₁^b ∂h₂^a)`
    have hswap : ∑ a, ∑ b, D 0 i.succ a b * (d1 h₂ i.succ p b * h₁ p a) =
        -∑ a, ∑ b, D 0 i.succ a b * (h₁ p b * d1 h₂ i.succ p a) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hDab]; ring
    have e : ∀ a b, D 0 i.succ a b * (d1 h₁ i.succ p b * h₂ p a - d1 h₂ i.succ p b * h₁ p a) =
        D 0 i.succ a b * (d1 h₁ i.succ p b * h₂ p a) - D 0 i.succ a b * (d1 h₂ i.succ p b * h₁ p a) :=
      fun a b => by ring
    simp only [e, Finset.sum_sub_distrib, hswap, mul_add, Finset.sum_add_distrib]
    ring
  -- each spatial divergence integrates to zero
  have hYc : ∀ i, ContDiff ℝ 1 (Y i) := by
    intro i
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (contDiff_const.mul (contDiff_pi.1 (hh₁.of_le (by norm_num)) b)).mul
        (contDiff_pi.1 (hh₂.of_le (by norm_num)) a)
  have hzero : ∀ i, ∫ x, fderiv ℝ (Y i) (t, x) (dirv i.succ) = 0 := by
    intro i
    set Yt : E3 → ℝ := fun x => Y i (t, x)
    have hYt : ContDiff ℝ 1 Yt := (hYc i).comp (contDiff_const.prodMk contDiff_id)
    have hcs : HasCompactSupport Yt :=
      HasCompactSupport.intro (hK |t|) fun x hx => by simp [Yt, Y, hK₁ |t| t x le_rfl hx, hK₂ |t| t x le_rfl hx]
    have hsl : ∀ x, fderiv ℝ (Y i) (t, x) (dirv i.succ) =
        fderiv ℝ Yt x (EuclideanSpace.single i 1) := by
      intro x
      have hin : HasFDerivAt (fun y : E3 => ((t, y) : ST)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
        hasFDerivAt_prodMk_right t x
      have := (((hYc i).differentiable (by norm_num) (t, x)).hasFDerivAt.comp x hin).fderiv
      rw [show fderiv ℝ Yt x = _ from this]
      rfl
    simp only [hsl]
    have hcd : Continuous fun x => fderiv ℝ Yt x (EuclideanSpace.single i 1) :=
      (hYt.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have h1 : MeasureTheory.Integrable fun x =>
        fderiv ℝ (fun _ : E3 => (1 : ℝ)) x (EuclideanSpace.single i 1) * Yt x := by simp
    have h2 : MeasureTheory.Integrable fun x => (1 : ℝ) * fderiv ℝ Yt x (EuclideanSpace.single i 1) := by
      simpa using hcd.integrable_of_hasCompactSupport (hcs.fderiv_apply (𝕜 := ℝ) _)
    have h3 : MeasureTheory.Integrable fun x => (1 : ℝ) * Yt x := by
      simpa using hYt.continuous.integrable_of_hasCompactSupport hcs
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => differentiableAt_const _) (fun x _ => hYt.differentiable (by norm_num) x)
    simpa using this
  -- integrate
  have hint : ∀ {C₀ : Fin 4 → Fin 4 → Fin m → Fin m → ℝ},
      MeasureTheory.Integrable fun x : E3 => curr C₀ h₁ h₂ 0 (t, x) := by
    intro C₀
    have hc : Continuous fun x : E3 => curr C₀ h₁ h₂ 0 (t, x) :=
      (curr_contDiff C₀ hh₁ hh₂ 0).continuous.comp (continuous_const.prodMk continuous_id)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (hK |t|) fun x hx => ?_)
    simp [curr, theta, hK₁ |t| t x le_rfl hx, hK₂ |t| t x le_rfl hx]
  have hdivint : ∀ i, MeasureTheory.Integrable fun x : E3 => fderiv ℝ (Y i) (t, x) (dirv i.succ) := by
    intro i
    have hc : Continuous fun x : E3 => fderiv ℝ (Y i) (t, x) (dirv i.succ) :=
      (((hYc i).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (hK (|t| + 1)) fun x hx => ?_)
    -- `Y i` vanishes on the open set `(t − 1, t + 1) × K(|t| + 1)ᶜ`
    have hev : Y i =ᶠ[nhds ((t, x) : ST)] fun _ => 0 := by
      have hopen : IsOpen {q : ST | |q.1| < |t| + 1 ∧ q.2 ∉ K (|t| + 1)} :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          ((hK _).isClosed.isOpen_compl.preimage continuous_snd)
      filter_upwards [hopen.mem_nhds (show |((t, x) : ST).1| < |t| + 1 ∧ ((t, x) : ST).2 ∉ K (|t| + 1) from ⟨lt_add_one _, hx⟩)] with q hq
      simp [Y, hK₁ _ q.1 q.2 hq.1.le hq.2, hK₂ _ q.1 q.2 hq.1.le hq.2]
    simp [hev.fderiv_eq]
  have := MeasureTheory.integral_sub (hint (C₀ := C')) (hint (C₀ := C))
  rw [show (fun x => curr C' h₁ h₂ 0 (t, x) - curr C h₁ h₂ 0 (t, x)) =
    fun x => ∑ i, fderiv ℝ (Y i) (t, x) (dirv i.succ) from funext fun x => hdiff (t, x),
    MeasureTheory.integral_finsetSum _ fun i _ => hdivint i] at this
  simp only [hzero, Finset.sum_const_zero] at this
  linarith

/-! ## The reduced form on a polarization sector -/

/-- **`Ω` on a polarization sector.** If the fields take values in a set `P` of components on
which `C^{00}_{ab} = κ δ_{ab}` and `C^{0i}_{ab} = 0` (a sector with canonical momentum
`π_a = κ ∂_t h_a`), then `ω⁰ = κ Σ_a (∂_t h₁^a h₂^a − ∂_t h₂^a h₁^a)`: on the slice, `Ω` is `κ` times
the reduced form `∫ (v₁ q₂ − v₂ q₁)` of the Cauchy data `(q, v) = (h, ∂_t h)` (`omegaRed`). -/
theorem omega_sector (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) (P : Set (Fin m)) (κ : ℝ)
    (h00 : ∀ a ∈ P, ∀ b ∈ P, C 0 0 a b = if a = b then κ else 0)
    (h0i : ∀ i : Fin 3, ∀ a ∈ P, ∀ b ∈ P, C 0 i.succ a b = 0) {h₁ h₂ : ST → Fin m → ℝ}
    (hP₁ : ∀ p a, a ∉ P → h₁ p a = 0) (hP₂ : ∀ p a, a ∉ P → h₂ p a = 0)
    (hd₁ : ∀ p, DifferentiableAt ℝ h₁ p) (hd₂ : ∀ p, DifferentiableAt ℝ h₂ p) (p : ST) :
    curr C h₁ h₂ 0 p = κ * ∑ a, (d1 h₁ 0 p a * h₂ p a - d1 h₂ 0 p a * h₁ p a) := by
  classical
  -- derivatives of the fields vanish off the sector
  have hdP : ∀ {h : ST → Fin m → ℝ}, (∀ p a, a ∉ P → h p a = 0) → (∀ p, DifferentiableAt ℝ h p) →
      ∀ ν p a, a ∉ P → d1 h ν p a = 0 := by
    intro h hP hd ν p a ha
    have : (fun q => h q a) = fun _ => 0 := funext fun q => hP q a ha
    rw [d1, fderiv_comp_apply (hd p), this]
    simp
  have hterm : ∀ {h k : ST → Fin m → ℝ}, (∀ p a, a ∉ P → h p a = 0) →
      (∀ p, DifferentiableAt ℝ h p) → (∀ p a, a ∉ P → k p a = 0) →
      theta C h k 0 p = κ * ∑ a, d1 h 0 p a * k p a := by
    intro h k hPh hdh hPk
    unfold theta
    rw [Fin.sum_univ_succ]
    have hzero : ∀ i : Fin 3, ∑ a, ∑ b, C 0 i.succ a b * (d1 h i.succ p b * k p a) = 0 := by
      intro i
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases ha : a ∈ P
      · by_cases hb : b ∈ P
        · rw [h0i i a ha b hb, zero_mul]
        · rw [hdP hPh hdh _ p b hb]; ring
      · rw [hPk p a ha]; ring
    simp only [hzero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ P
    · rw [Finset.sum_eq_single a]
      · rw [h00 a ha a ha, if_pos rfl]
      · intro b _ hba
        by_cases hb : b ∈ P
        · rw [h00 a ha b hb, if_neg (Ne.symm hba)]; ring
        · rw [hdP hPh hdh _ p b hb]; ring
      · simp
    · rw [hPk p a ha]
      simp
  rw [curr, hterm hP₁ hd₁ hP₂, hterm hP₂ hd₂ hP₁, ← mul_sub, ← Finset.sum_sub_distrib]

/-- First derivatives of a field with values in the kernel of a constraint matrix stay in it. -/
theorem d1_constraint {s : ℕ} (A : Fin s → Fin m → ℝ) {h : ST → Fin m → ℝ}
    (hd : ∀ p, DifferentiableAt ℝ h p) (hL : ∀ p j, ∑ a, A j a * h p a = 0) (ν : Fin 4) (p : ST)
    (j : Fin s) : ∑ a, A j a * d1 h ν p a = 0 := by
  have hz : (fun q => ∑ a, A j a * h q a) = fun _ => 0 := funext fun q => hL q j
  have hda : ∀ a, DifferentiableAt ℝ (fun q => h q a) p := fun a =>
    ((pr a).differentiableAt).comp p (hd p)
  have hs : HasFDerivAt (fun q => ∑ a, A j a * h q a)
      (∑ a, A j a • fderiv ℝ (fun q => h q a) p) p :=
    HasFDerivAt.fun_sum fun a _ => (hda a).hasFDerivAt.const_mul (A j a)
  have h0 : (∑ a, A j a • fderiv ℝ (fun q => h q a) p) (dirv ν) = 0 := by
    rw [← hs.fderiv, hz]; simp
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [d1, fderiv_comp_apply (hd p)]

/-- **The symplectic current on a constrained sector** (Proposition «Covariant symplectic
structure», reduced form). For fields whose values satisfy linear constraints `A h = 0` (e.g. the
transverse traceless conditions `h_{0μ} = 0`, `tr h = 0`), if on the constrained subspace the
coefficients satisfy `C^{00}(x, y) = κ x·y` and `C^{0i}(x, y) = 0`, the current is
`κ Σ_a (∂_t h₁^a h₂^a − ∂_t h₂^a h₁^a)`. -/
theorem omega_constrained {s : ℕ} (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) (A : Fin s → Fin m → ℝ)
    (κ : ℝ)
    (h00 : ∀ x y : Fin m → ℝ, (∀ j, ∑ a, A j a * x a = 0) → (∀ j, ∑ a, A j a * y a = 0) →
      ∑ a, ∑ b, C 0 0 a b * (y b * x a) = κ * ∑ a, y a * x a)
    (h0i : ∀ i : Fin 3, ∀ x y : Fin m → ℝ, (∀ j, ∑ a, A j a * x a = 0) →
      (∀ j, ∑ a, A j a * y a = 0) → ∑ a, ∑ b, C 0 i.succ a b * (y b * x a) = 0)
    {h₁ h₂ : ST → Fin m → ℝ} (hd₁ : ∀ p, DifferentiableAt ℝ h₁ p)
    (hd₂ : ∀ p, DifferentiableAt ℝ h₂ p) (hL₁ : ∀ p j, ∑ a, A j a * h₁ p a = 0)
    (hL₂ : ∀ p j, ∑ a, A j a * h₂ p a = 0) (p : ST) :
    curr C h₁ h₂ 0 p = κ * ∑ a, (d1 h₁ 0 p a * h₂ p a - d1 h₂ 0 p a * h₁ p a) := by
  have hterm : ∀ {h k : ST → Fin m → ℝ}, (∀ p, DifferentiableAt ℝ h p) →
      (∀ p j, ∑ a, A j a * h p a = 0) → (∀ p j, ∑ a, A j a * k p a = 0) →
      theta C h k 0 p = κ * ∑ a, d1 h 0 p a * k p a := by
    intro h k hdh hLh hLk
    unfold theta
    rw [Fin.sum_univ_succ]
    have hz : ∀ i : Fin 3, ∑ a, ∑ b, C 0 i.succ a b * (d1 h i.succ p b * k p a) = 0 := fun i =>
      h0i i (k p) (d1 h i.succ p) (hLk p) (d1_constraint A hdh hLh i.succ p)
    simp only [hz, Finset.sum_const_zero, add_zero]
    rw [h00 (k p) (d1 h 0 p) (hLk p) (d1_constraint A hdh hLh 0 p)]
  rw [curr, hterm hd₁ hL₁ hL₂, hterm hd₂ hL₂ hL₁, ← mul_sub, ← Finset.sum_sub_distrib]

/-- The reduced symplectic form on Cauchy data `(h, ḣ)` of a slice. -/
noncomputable def omegaData (κ : ℝ) (x y : (E3 → Fin m → ℝ) × (E3 → Fin m → ℝ)) : ℝ :=
  κ * ∫ z, ∑ a, (x.2 z a * y.1 z a - y.2 z a * x.1 z a)

/-- **The reduced symplectic form is nondegenerate** on any space of continuous compactly
supported Cauchy data closed under `(h, ḣ) ↦ (ḣ, −h)`: pairing with that datum gives
`κ ∫ (|ḣ|² + |h|²)`. -/
theorem omegaData_nondegenerate {κ : ℝ} (hκ : κ ≠ 0)
    (D : Set ((E3 → Fin m → ℝ) × (E3 → Fin m → ℝ)))
    (hcont : ∀ x ∈ D, Continuous x.1 ∧ Continuous x.2 ∧ HasCompactSupport x.1 ∧ HasCompactSupport x.2)
    (hswap : ∀ x ∈ D, ((x.2, -x.1) : (E3 → Fin m → ℝ) × (E3 → Fin m → ℝ)) ∈ D)
    {x : (E3 → Fin m → ℝ) × (E3 → Fin m → ℝ)} (hx : x ∈ D) (h0 : ∀ y ∈ D, omegaData κ x y = 0) :
    x = 0 := by
  obtain ⟨c1, c2, k1, k2⟩ := hcont x hx
  have e := h0 _ (hswap x hx)
  simp only [omegaData] at e
  set f : E3 → ℝ := fun z => ∑ a, (x.2 z a * x.2 z a + x.1 z a * x.1 z a)
  have hf0 : 0 ≤ f := fun z => Finset.sum_nonneg fun a _ => by nlinarith
  have hfc : Continuous f := continuous_finsetSum _ fun a _ =>
    (((continuous_apply a).comp c2).mul ((continuous_apply a).comp c2)).add
      (((continuous_apply a).comp c1).mul ((continuous_apply a).comp c1))
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.intro (k1.isCompact.union k2.isCompact)
    intro z hz
    simp only [Set.mem_union, not_or] at hz
    have h1 : x.1 z = 0 := image_eq_zero_of_notMem_tsupport hz.1
    have h2 : x.2 z = 0 := image_eq_zero_of_notMem_tsupport hz.2
    simp [f, h1, h2]
  have hint : ∫ z, f z = 0 := by
    have := (mul_eq_zero.mp e).resolve_left hκ
    simpa [f] using this
  have hz := (MeasureTheory.integral_eq_zero_iff_of_nonneg hf0 (hfc.integrable_of_hasCompactSupport hfs)).mp hint
  have hfz : f = 0 := (hfc.ae_eq_iff_eq MeasureTheory.volume continuous_const).mp hz
  have hcomp : ∀ z a, x.1 z a = 0 ∧ x.2 z a = 0 := by
    intro z a
    have hz' := congrFun hfz z
    have hsum : ∑ b, (x.2 z b * x.2 z b + x.1 z b * x.1 z b) = 0 := hz'
    have hle := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by nlinarith)).mp hsum a (Finset.mem_univ a)
    constructor <;> nlinarith [mul_self_nonneg (x.1 z a), mul_self_nonneg (x.2 z a)]
  exact Prod.ext (funext fun z => funext fun a => (hcomp z a).1)
    (funext fun z => funext fun a => (hcomp z a).2)

/-- Derivative of the Euler operator of a smooth field: `∂_ρ (𝕂h)_b = −Σ C^{μν}_{ba} ∂_ρ∂_μ∂_ν h^a`. -/
theorem euler_d1 (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ) {h : ST → Fin m → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (p : ST) (b : Fin m) (ρ : Fin 4) :
    fderiv ℝ (fun q => euler C (fun μ ν => d2 h μ ν q) b) p (dirv ρ) =
      -∑ μ, ∑ ν, ∑ a, C μ ν b a * d3 h ρ μ ν p a := by
  have hd : ∀ μ ν a, DifferentiableAt ℝ (fun q => d2 h μ ν q a) p := fun μ ν a =>
    (contDiff_pi.1 (d2_smooth hh μ ν) a).differentiable (by simp) p
  have hs : HasFDerivAt (fun q => euler C (fun μ ν => d2 h μ ν q) b)
      (-∑ μ, ∑ ν, ∑ a, C μ ν b a • fderiv ℝ (fun q => d2 h μ ν q a) p) p := by
    unfold euler
    exact (HasFDerivAt.fun_sum fun μ _ => HasFDerivAt.fun_sum fun ν _ => HasFDerivAt.fun_sum
      fun a _ => (hd μ ν a).hasFDerivAt.const_mul (C μ ν b a)).neg
  rw [hs.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold d3
  exact (fderiv_comp_apply ((d2_smooth hh μ ν).differentiable (by simp) p) (dirv ρ) a).symm

/-- **The source of the sourced law is conserved (Noether–Bianchi identity).** For a constant
coefficient operator `𝕂h = −Σ C ∂∂h` with symmetric coefficients whose symbol annihilates the
linearized relabellings to third order (the cubic condition, `noether_cubic`), the source
`J := 𝕂h` of any smooth field satisfies `Σ_ρ Σ_b G^ρ_{bc} ∂_ρ J_b = 0` pointwise: the weak covariant
conservation `∂_μ J^{μν} = 0` on the flat carrier, used in Corollary «Inertia and free fall» and
in Proposition «Universal infrared static Green tail». -/
theorem source_div_free (C : Fin 4 → Fin 4 → Fin m → Fin m → ℝ)
    (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) (G : Fin 4 → Fin m → Fin r → ℝ)
    (hcub : ∀ a c, ∀ k : Fin 4 → ℝ, tri (fun μ ν ρ => ∑ b, C μ ν a b * G ρ b c) k k k = 0)
    {h : ST → Fin m → ℝ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (p : ST) (c : Fin r) :
    ∑ ρ, ∑ b, G ρ b c * fderiv ℝ (fun q => euler C (fun μ ν => d2 h μ ν q) b) p (dirv ρ) = 0 := by
  simp only [euler_d1 C hh p]
  have key : ∀ a, ∑ ν, ∑ μ, ∑ ρ, (∑ b, C μ ν b a * G ρ b c) * d3 h ρ μ ν p a = 0 := by
    intro a
    have hW : (fun ν μ ρ => ∑ b, C μ ν b a * G ρ b c) = fun ν μ ρ => ∑ b, C ν μ a b * G ρ b c := by
      funext ν μ ρ; refine Finset.sum_congr rfl fun b _ => ?_; rw [hC ν μ a b]
    have hc' : ∀ k : Fin 4 → ℝ, tri (fun ν μ ρ => ∑ b, C μ ν b a * G ρ b c) k k k = 0 := by
      rw [hW]; exact hcub a c
    exact cubic_contract_symm _ hc' (fun ν μ ρ => d3 h ρ μ ν p a)
      (fun i j l => by
        show d3 h l j i p a = d3 h l i j p a
        rw [d3_symm23 hh])
      (fun i j l => by
        show d3 h l j i p a = d3 h j l i p a
        rw [d3_symm12 hh])
  set X : Fin 4 → Fin m → Fin 4 → Fin 4 → Fin m → ℝ :=
    fun ρ b μ ν a => G ρ b c * (C μ ν b a * d3 h ρ μ ν p a)
  have e1 : ∑ ρ, ∑ b, G ρ b c * -∑ μ, ∑ ν, ∑ a, C μ ν b a * d3 h ρ μ ν p a =
      -∑ ρ, ∑ b, ∑ μ, ∑ ν, ∑ a, X ρ b μ ν a := by
    simp only [X, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  have e2 : ∑ ρ, ∑ b, ∑ μ, ∑ ν, ∑ a, X ρ b μ ν a = ∑ a, ∑ ν, ∑ μ, ∑ ρ, ∑ b, X ρ b μ ν a := by
    calc ∑ ρ, ∑ b, ∑ μ, ∑ ν, ∑ a, X ρ b μ ν a
        = ∑ ρ, ∑ b, ∑ μ, ∑ a, ∑ ν, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ, ∑ b, ∑ a, ∑ μ, ∑ ν, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ, ∑ a, ∑ b, ∑ μ, ∑ ν, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ ρ, ∑ b, ∑ μ, ∑ ν, X ρ b μ ν a := Finset.sum_comm
      _ = ∑ a, ∑ ρ, ∑ b, ∑ ν, ∑ μ, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ ρ, ∑ ν, ∑ b, ∑ μ, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ ν, ∑ ρ, ∑ b, ∑ μ, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ ν, ∑ ρ, ∑ μ, ∑ b, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ ν, ∑ μ, ∑ ρ, ∑ b, X ρ b μ ν a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have e3 : ∀ a, ∑ ν, ∑ μ, ∑ ρ, ∑ b, X ρ b μ ν a =
      ∑ ν, ∑ μ, ∑ ρ, (∑ b, C μ ν b a * G ρ b c) * d3 h ρ μ ν p a := by
    intro a
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [X]; ring
  rw [e1, e2, Finset.sum_congr rfl fun a _ => e3 a, Finset.sum_eq_zero fun a _ => key a, neg_zero]

end QEG.PaperI.Symplectic
