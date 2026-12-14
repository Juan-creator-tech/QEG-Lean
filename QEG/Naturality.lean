module

public import QEG.Christoffel

@[expose] public section

/-!
# QEG, Paper I, Eq. (LC): the natural first-order connection is Levi-Civita

A first-order connection operator assigns to the 1-jet `(G, ∂G)` of the metric at
a point the components `Γ^ρ_{μν}`. It is natural when it obeys the transformation
law of an affine connection under every change of chart to second order at the
point, `x = A y + ½ B(y, y)`:

* the jet transforms as `G' = Aᵀ G A`,
  `∂'_c G'_{ka} = A^p_c A^d_k A^e_a ∂_p G_{de} + G_{de}(B^d_{kc} A^e_a + A^d_k B^e_{ac})`;
* the connection transforms as `Γ' = A⁻¹ (Γ(A·, A·) + B)`.

`natural_eq_levi_civita`: a natural operator equals the Levi-Civita connection on
every nondegenerate jet. The chart change `x = y + ½ B(y,y)` with `B` built from
`∂G` removes the first derivatives, and the reflection `x = -y`, which lies in
`O(G)` for every `G`, forces the connection at a jet with `∂G = 0` to vanish,
because it acts on the `(1,2)` tensor by `(-1)³ = -1`.
-/

namespace QEG.Naturality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A 1-jet of a metric at a point: `g_{ab}` and `dg k a b = ∂_k g_{ab}`. -/
structure Jet (ι : Type*) where
  g : Matrix ι ι ℝ
  dg : ι → ι → ι → ℝ

/-- A jet of a nondegenerate metric. -/
def Jet.Admissible (J : Jet ι) : Prop :=
  J.g.transpose = J.g ∧ J.g.det ≠ 0 ∧ ∀ k a b, J.dg k a b = J.dg k b a

/-- The jet in the chart `x = A y + ½ B(y,y)`. -/
def transformJet (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) (J : Jet ι) : Jet ι where
  g := A.transpose * J.g * A
  dg := fun c k a =>
    (∑ p, ∑ d, ∑ e, A p c * A d k * A e a * J.dg p d e) +
      ∑ d, ∑ e, J.g d e * (B d k c * A e a + A d k * B e a c)

/-- The transformation law of an affine connection. -/
noncomputable def transformConn (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (Γ : ι → ι → ι → ℝ) : ι → ι → ι → ℝ :=
  fun ρ μ ν => ∑ σ, A⁻¹ ρ σ * ((∑ α, ∑ β, Γ σ α β * A α μ * A β ν) + B σ μ ν)

/-- A first-order connection operator is natural when it obeys the affine law under
every second-order change of chart, on admissible jets. -/
def Natural (C : Jet ι → ι → ι → ι → ℝ) : Prop :=
  ∀ (J : Jet ι) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ), J.Admissible → A.det ≠ 0 →
    (∀ σ μ ν, B σ μ ν = B σ ν μ) →
    C (transformJet A B J) = transformConn A B (C J)

/-- The Levi-Civita connection of a jet. -/
noncomputable def leviCivita (J : Jet ι) : ι → ι → ι → ℝ :=
  fun ρ μ ν => (1 / 2) * ∑ σ, J.g⁻¹ ρ σ * (J.dg μ σ ν + J.dg ν σ μ - J.dg σ μ ν)

/-- The quadratic part of the normal chart: `L_{e,ka} = -½(∂_k g_{ea} + ∂_a g_{ek} - ∂_e g_{ka})`,
raised with `g⁻¹`. -/
noncomputable def normalB (J : Jet ι) : ι → ι → ι → ℝ :=
  fun d k a => ∑ e, J.g⁻¹ d e * (-(1 / 2) * (J.dg k e a + J.dg a e k - J.dg e k a))

theorem normalB_symm (J : Jet ι) (hJ : J.Admissible) (d k a : ι) :
    normalB J d k a = normalB J d a k := by
  unfold normalB
  apply Finset.sum_congr rfl; intro e _
  rw [hJ.2.2 e k a]; ring

/-- Lowering the quadratic part with `g` gives back `L`. -/
theorem lower_normalB (J : Jet ι) (hJ : J.Admissible) (e k a : ι) :
    ∑ d, J.g e d * normalB J d k a = -(1 / 2) * (J.dg k e a + J.dg a e k - J.dg e k a) := by
  have hinv : J.g * J.g⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hJ.2.1)
  unfold normalB
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ e', ∑ d, J.g e d * (J.g⁻¹ d e' * (-(1 / 2) * (J.dg k e' a + J.dg a e' k - J.dg e' k a)))
      = (J.g * J.g⁻¹) e e' * (-(1 / 2) * (J.dg k e' a + J.dg a e' k - J.dg e' k a)) := by
    intro e'
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _; ring
  simp only [this, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The normal chart removes the first derivatives of the metric. -/
theorem transformJet_normal (J : Jet ι) (hJ : J.Admissible) :
    transformJet 1 (normalB J) J = ⟨J.g, fun _ _ _ => 0⟩ := by
  have hsym : ∀ a b, J.g a b = J.g b a := fun a b => by
    have := congrFun (congrFun hJ.1 b) a
    simpa [Matrix.transpose_apply] using this
  unfold transformJet
  congr 1
  · simp
  · funext c k a
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsplit : ∀ x : ι, ∑ y, J.g x y * ((if y = a then normalB J x k c else 0) +
        if x = k then normalB J y a c else 0) =
        J.g x a * normalB J x k c + if x = k then ∑ y, J.g x y * normalB J y a c else 0 := by
      intro x
      rw [Finset.sum_congr rfl (fun y _ => mul_add _ _ _), Finset.sum_add_distrib]
      congr 1
      · simp [mul_ite]
      · split_ifs <;> simp
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : ∑ d, J.g d a * normalB J d k c = ∑ d, J.g a d * normalB J d k c := by
      apply Finset.sum_congr rfl; intro d _; rw [hsym d a]
    rw [h1, lower_normalB J hJ, lower_normalB J hJ]
    linarith [hJ.2.2 c a k]

/-- The reflection `x = -y` leaves a jet with `∂G = 0` unchanged. -/
theorem transformJet_neg (g : Matrix ι ι ℝ) :
    transformJet (-1) (fun _ _ _ => 0) ⟨g, fun _ _ _ => 0⟩ = ⟨g, fun _ _ _ => 0⟩ := by
  unfold transformJet
  congr 1
  · simp
  · funext c k a; simp

theorem transformConn_neg (Γ : ι → ι → ι → ℝ) :
    transformConn (-1) (fun _ _ _ => 0) Γ = fun ρ μ ν => -Γ ρ μ ν := by
  funext ρ μ ν
  unfold transformConn
  have hinv : (-1 : Matrix ι ι ℝ)⁻¹ = -1 := by
    rw [Matrix.inv_eq_left_inv]; simp
  rw [hinv]
  simp [Matrix.neg_apply, Matrix.one_apply]

theorem transformConn_one (B Γ : ι → ι → ι → ℝ) :
    transformConn 1 B Γ = fun ρ μ ν => Γ ρ μ ν + B ρ μ ν := by
  funext ρ μ ν
  unfold transformConn
  simp [Matrix.one_apply]

/-- **The natural first-order connection is Levi-Civita.** -/
theorem natural_eq_levi_civita (C : Jet ι → ι → ι → ι → ℝ) (hC : Natural C)
    (J : Jet ι) (hJ : J.Admissible) : C J = leviCivita J := by
  -- the connection vanishes on a jet with `∂G = 0`
  have hJ0 : (⟨J.g, fun _ _ _ => 0⟩ : Jet ι).Admissible := ⟨hJ.1, hJ.2.1, fun _ _ _ => rfl⟩
  have hdet : (-1 : Matrix ι ι ℝ).det ≠ 0 := by
    rw [Matrix.det_neg, Matrix.det_one]; simp
  have hneg := hC ⟨J.g, fun _ _ _ => 0⟩ (-1) (fun _ _ _ => 0) hJ0 hdet (fun _ _ _ => rfl)
  rw [transformJet_neg, transformConn_neg] at hneg
  have hzero : C ⟨J.g, fun _ _ _ => 0⟩ = fun _ _ _ => 0 := by
    funext ρ μ ν
    have := congrFun (congrFun (congrFun hneg ρ) μ) ν
    try simp only at this
    linarith
  -- the normal chart relates `C J` to it
  have hone := hC J 1 (normalB J) hJ (by simp) (normalB_symm J hJ)
  rw [transformJet_normal J hJ, transformConn_one, hzero] at hone
  funext ρ μ ν
  have h := congrFun (congrFun (congrFun hone ρ) μ) ν
  try simp only at h
  have hC' : C J ρ μ ν = -normalB J ρ μ ν := by linarith
  rw [hC']
  unfold normalB leviCivita
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro σ _
  ring

/-- The 1-jet of a metric field at a point. -/
noncomputable def jetOf (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Jet ι :=
  ⟨G x, fun k a b => QEG.Connection.pd (fun y => G y a b) k x⟩

/-- **The connection of Section 7 is the natural one.** At every point where the
metric is nondegenerate, the connection used in the force law is the value of any
natural first-order connection operator. -/
theorem christoffel_eq_natural (C : Jet ι → ι → ι → ι → ℝ) (hC : Natural C)
    (G : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (hJ : (jetOf G x).Admissible) :
    QEG.Connection.christoffel G x = C (jetOf G x) := by
  rw [natural_eq_levi_civita C hC _ hJ]
  funext ρ μ ν
  rfl

end QEG.Naturality
