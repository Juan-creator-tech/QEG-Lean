module

public import QEG.Gravity.EtaDerived
public import QEG.Gravity.RetainedWindow

/-!
# The vertex as a form relative to the fast operator

CJP supplement, after Lemma S-dressed. The vertex of one block step is a sum of six vertices of
degree one, `u_i ⊗ κ⁺F_{u_i}`, and twenty-one of degree two, `u_iu_j ⊗ κ⁺F_{ij}`, where the retained
operators act on the retained window (a finite-dimensional space `d`) and the factors on the fast
space `E`. A retained operator `A` with eigenvalues of modulus at most `a` and a fast factor with
`|⟨y, κ⁺F y⟩| ≤ c ⟨y, H_f' y⟩` give `|⟨x, (A ⊗ κ⁺F) x⟩| ≤ a c ⟨x, (1 ⊗ H_f') x⟩`
(`tform_bound`, through the spectral theorem, `tform_spectral`). With the window bounds
`3 U₂^{1/2}` and `12 U₂` and Lemma S-dressed (e) the vertex obeys the form bound used for `η_b`
(`vertex_form_bound`), and `η_b < 10⁻¹⁹` follows (`eta_from_vertex`).
-/

@[expose] public section

namespace QEG.Gravity.VertexForm

open Matrix

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : Type*} [Fintype d] [DecidableEq d]

/-- The form of `A ⊗ F` on `x : d → E`. -/
noncomputable def tform (A : Matrix d d ℝ) (F : LinearMap.BilinForm ℝ E) (x : d → E) : ℝ :=
  ∑ m, ∑ m', A m m' * F (x m) (x m')

theorem udu_apply (U : Matrix d d ℝ) (lam : d → ℝ) (m m' : d) :
    (U * diagonal lam * Uᵀ) m m' = ∑ k, U m k * lam k * U m' k := by
  simp [Matrix.mul_apply, diagonal_apply, transpose_apply]

theorem tform_diag (U : Matrix d d ℝ) (lam : d → ℝ) (F : LinearMap.BilinForm ℝ E) (x : d → E) :
    tform (U * diagonal lam * Uᵀ) F x =
      ∑ k, lam k * F (∑ m, U m k • x m) (∑ m, U m k • x m) := by
  have rhs : ∀ k, lam k * F (∑ m, U m k • x m) (∑ m, U m k • x m) =
      ∑ m, ∑ m', U m k * lam k * U m' k * F (x m) (x m') := by
    intro k
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro m' _; ring
  calc tform (U * diagonal lam * Uᵀ) F x
      = ∑ m, ∑ m', ∑ k, U m k * lam k * U m' k * F (x m) (x m') := by
        simp only [tform, udu_apply, Finset.sum_mul]
    _ = ∑ m, ∑ k, ∑ m', U m k * lam k * U m' k * F (x m) (x m') :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ k, ∑ m, ∑ m', U m k * lam k * U m' k * F (x m) (x m') := Finset.sum_comm
    _ = _ := (Finset.sum_congr rfl fun k _ => (rhs k)).symm

theorem tform_bound (U : Matrix d d ℝ) (hU : U * Uᵀ = 1) (lam : d → ℝ) {a α : ℝ}
    (hlam : ∀ k, |lam k| ≤ a) (F H : LinearMap.BilinForm ℝ E)
    (hF : ∀ y, |F y y| ≤ α * H y y) (x : d → E) :
    |tform (U * diagonal lam * Uᵀ) F x| ≤ a * α * tform 1 H x := by
  have hH : tform 1 H x = ∑ k, H (∑ m, U m k • x m) (∑ m, U m k • x m) := by
    have := tform_diag U (fun _ => 1) H x
    simp only [diagonal_one, Matrix.mul_one, hU, one_mul] at this
    exact this
  rw [tform_diag, hH, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  set z := ∑ m, U m k • x m
  have h0 : 0 ≤ α * H z z := le_trans (abs_nonneg _) (hF z)
  rw [abs_mul]
  calc |lam k| * |F z z| ≤ a * (α * H z z) :=
        mul_le_mul (hlam k) (hF z) (abs_nonneg _) (le_trans (abs_nonneg _) (hlam k))
    _ = a * α * H z z := by ring

theorem map_star_real (M : Matrix d d ℝ) : M.map (starRingEnd ℝ) = M := by
  ext i j; simp

/-- The spectral theorem for real symmetric matrices, in the form used here. -/
theorem spectral_real (A : Matrix d d ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix d d ℝ, U * Uᵀ = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix d d ℝ), ?_, ?_⟩
  · have := (mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
    simpa [star_eq_conjTranspose, conjTranspose, map_star_real] using this
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose, map_star_real]

/-- **Tensor form bound.** A symmetric retained operator with eigenvalues of modulus at most `a`
and a fast factor bounded by `c H` in forms give `|⟨x,(A ⊗ F)x⟩| ≤ a c ⟨x,(1 ⊗ H)x⟩`. -/
theorem tform_spectral (A : Matrix d d ℝ) (hA : A.IsHermitian) {a c : ℝ}
    (heig : ∀ k, |hA.eigenvalues k| ≤ a) (F H : LinearMap.BilinForm ℝ E)
    (hF : ∀ y, |F y y| ≤ c * H y y) (x : d → E) :
    |tform A F x| ≤ a * c * tform 1 H x := by
  obtain ⟨U, hU, hAU⟩ := spectral_real A hA
  rw [hAU]
  exact tform_bound U hU _ heig F H hF x

/-- **The vertex form bound.** Six retained operators of degree one with eigenvalues at most
`3 U₂^{1/2}`, twenty-one of degree two with eigenvalues at most `12 U₂`, the degree-one factors
bounded by `α H_f'` (Lemma S-dressed (e)) and the quadratic factors by `(3/8) C_*² κ⁺ H_f'`: the
vertex form is bounded by `(6·3 U₂^{1/2} α + 21·12 U₂ (3/8) C_*² κ⁺) ⟨x, H_f' x⟩`. -/
theorem vertex_form_bound (A₁ : Fin 6 → Matrix d d ℝ) (hA₁ : ∀ i, (A₁ i).IsHermitian)
    (A₂ : Fin 21 → Matrix d d ℝ) (hA₂ : ∀ p, (A₂ p).IsHermitian) {U α κp : ℝ}
    (heig₁ : ∀ i k, |(hA₁ i).eigenvalues k| ≤ 3 * Real.sqrt U)
    (heig₂ : ∀ p k, |(hA₂ p).eigenvalues k| ≤ 12 * U)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H : LinearMap.BilinForm ℝ E)
    (hF₁ : ∀ i y, |F₁ i y y| ≤ α * H y y) (hF₂ : ∀ p y, |F₂ p y y| ≤ 3 / 8 * 3 ^ 2 * κp * H y y)
    (x : d → E) :
    |∑ i, tform (A₁ i) (F₁ i) x + ∑ p, tform (A₂ p) (F₂ p) x| ≤
      (6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp)) * tform 1 H x := by
  have b₁ : ∀ i, |tform (A₁ i) (F₁ i) x| ≤ 3 * Real.sqrt U * α * tform 1 H x :=
    fun i => tform_spectral _ (hA₁ i) (heig₁ i) _ H (hF₁ i) x
  have b₂ : ∀ p, |tform (A₂ p) (F₂ p) x| ≤ 12 * U * (3 / 8 * 3 ^ 2 * κp) * tform 1 H x :=
    fun p => tform_spectral _ (hA₂ p) (heig₂ p) _ H (hF₂ p) x
  calc |∑ i, tform (A₁ i) (F₁ i) x + ∑ p, tform (A₂ p) (F₂ p) x|
      ≤ ∑ i, |tform (A₁ i) (F₁ i) x| + ∑ p, |tform (A₂ p) (F₂ p) x| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i : Fin 6, 3 * Real.sqrt U * α * tform 1 H x +
          ∑ _p : Fin 21, 12 * U * (3 / 8 * 3 ^ 2 * κp) * tform 1 H x :=
        add_le_add (Finset.sum_le_sum fun i _ => b₁ i) (Finset.sum_le_sum fun p _ => b₂ p)
    _ = _ := by simp; ring

/-- **`η_b < 10⁻¹⁹` from the vertex structure.** The vertex form bound replaces the relative bound
`hv` of `eta_derived`. -/
theorem eta_from_vertex (A₁ : Fin 6 → Matrix d d ℝ) (hA₁ : ∀ i, (A₁ i).IsHermitian)
    (A₂ : Fin 21 → Matrix d d ℝ) (hA₂ : ∀ p, (A₂ p).IsHermitian) {U α κp : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ 5.4e-48) (hU0 : 0 ≤ U) (hU : U < 5e48) (hκp0 : 0 ≤ κp)
    (hκp : κp ≤ 11 / 10 * 5.228e-96)
    (heig₁ : ∀ i k, |(hA₁ i).eigenvalues k| ≤ 3 * Real.sqrt U)
    (heig₂ : ∀ p k, |(hA₂ p).eigenvalues k| ≤ 12 * U)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H : LinearMap.BilinForm ℝ E)
    (hF₁ : ∀ i y, |F₁ i y y| ≤ α * H y y) (hF₂ : ∀ p y, |F₂ p y y| ≤ 3 / 8 * 3 ^ 2 * κp * H y y)
    (x : d → E) {E₀ Δ t n : ℝ} (hE0 : 0 ≤ E₀) (hE : E₀ < 36.4) (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (hn : 0 ≤ n) (hgap : Δ * n ≤ t) (hh : tform 1 H x = t + E₀ * n) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (A₁ i) (F₁ i) x + ∑ p, tform (A₂ p) (F₂ p) x| ≤ η * t :=
  EtaDerived.eta_derived α U κp E₀ Δ _ _ t n hα0 hα hU0 hU hκp0 hκp hE0 hE hΔ hΔ1 hn hgap hh
    (vertex_form_bound A₁ hA₁ A₂ hA₂ heig₁ heig₂ F₁ F₂ H hF₁ hF₂ x)

open RetainedWindow in
/-- **`η_b < 10⁻¹⁹` on the retained window.** The six retained coordinates are `U₂^{1/2}` times
`a_j + a_j†` and the twenty-one degree-two monomials `U₂` times the compressed products, on the
window of at most four quanta (`RetainedWindow`); their window bounds `3 U₂^{1/2}` and `12 U₂` are
derived (`coord_eig`, `pair_eig`), so only the fast form bounds of Lemma S-dressed (e) and the
carrier window remain as inputs. -/
theorem eta_window {E : Type*} [AddCommGroup E] [Module ℝ E] (pr : Fin 21 → Fin 6 × Fin 6)
    {U α κp : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 5.4e-48) (hU0 : 0 ≤ U) (hU : U < 5e48) (hκp0 : 0 ≤ κp)
    (hκp : κp ≤ 11 / 10 * 5.228e-96)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H : LinearMap.BilinForm ℝ E)
    (hF₁ : ∀ i y, |F₁ i y y| ≤ α * H y y) (hF₂ : ∀ p y, |F₂ p y y| ≤ 3 / 8 * 3 ^ 2 * κp * H y y)
    (x : Win (Fin 6) → E) {E₀ Δ t n : ℝ} (hE0 : 0 ≤ E₀) (hE : E₀ < 36.4)
    (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (hΔ1 : Δ ≤ 1) (hn : 0 ≤ n) (hgap : Δ * n ≤ t)
    (hh : tform 1 H x = t + E₀ * n) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (Real.sqrt U • winMat (ladK i)) (F₁ i) x +
        ∑ p, tform (U • winMat (pairK (pr p))) (F₂ p) x| ≤ η * t :=
  eta_from_vertex (fun i => Real.sqrt U • winMat (ladK i)) (fun i => coord_herm U i)
    (fun p => U • winMat (pairK (pr p))) (fun p => pair_herm U (pr p)) hα0 hα hU0 hU hκp0 hκp
    (fun i k => coord_eig hU0 i (coord_herm U i) k) (fun p k => pair_eig hU0 (pr p) (pair_herm U (pr p)) k)
    F₁ F₂ H hF₁ hF₂ x hE0 hE hΔ hΔ1 hn hgap hh

theorem tform_one (F : LinearMap.BilinForm ℝ E) (x : d → E) :
    tform 1 F x = ∑ m, F (x m) (x m) := by
  simp only [tform, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_ite_eq Finset.univ m (fun m' => F (x m) (x m'))]
  simp

open RetainedWindow in
/-- **`η_b < 10⁻¹⁹` on the retained window, with the gapped fast operator.** The fast space carries
the form `N` of the norm, the form `H` of `H_f'` and the form `T` of `T = Q(H_f' - E₀)Q`; on the
range of `Q` one has `⟨z, H' z⟩ = ⟨z, T z⟩ + E₀ |z|²` and the gap `⟨z, T z⟩ ≥ Δ |z|²`. For a state
`x` of the window with fast components in the range of `Q` the vertex obeys
`|⟨x, V x⟩| ≤ η_b ⟨x, (1 ⊗ T) x⟩` with `η_b < 10⁻¹⁹`. -/
theorem eta_window_gap {E : Type*} [AddCommGroup E] [Module ℝ E] (pr : Fin 21 → Fin 6 × Fin 6)
    {U α κp : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 5.4e-48) (hU0 : 0 ≤ U) (hU : U < 5e48) (hκp0 : 0 ≤ κp)
    (hκp : κp ≤ 11 / 10 * 5.228e-96)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H T Nf : LinearMap.BilinForm ℝ E) (RQ : Set E)
    (hF₁ : ∀ i y, |F₁ i y y| ≤ α * H y y) (hF₂ : ∀ p y, |F₂ p y y| ≤ 3 / 8 * 3 ^ 2 * κp * H y y)
    {E₀ Δ : ℝ} (hE0 : 0 ≤ E₀) (hE : E₀ < 36.4) (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hN : ∀ z, 0 ≤ Nf z z) (hdec : ∀ z ∈ RQ, H z z = T z z + E₀ * Nf z z)
    (hgapz : ∀ z ∈ RQ, Δ * Nf z z ≤ T z z)
    (x : Win (Fin 6) → E) (hx : ∀ m, x m ∈ RQ) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (Real.sqrt U • winMat (ladK i)) (F₁ i) x +
        ∑ p, tform (U • winMat (pairK (pr p))) (F₂ p) x| ≤ η * tform 1 T x := by
  have hm : 0 ≤ tform 1 Nf x := by rw [tform_one]; exact Finset.sum_nonneg fun m _ => hN _
  have hgap : Δ * tform 1 Nf x ≤ tform 1 T x := by
    rw [tform_one, tform_one, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hgapz _ (hx m)
  have hh : tform 1 H x = tform 1 T x + E₀ * tform 1 Nf x := by
    rw [tform_one, tform_one, tform_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hdec _ (hx m)
  exact eta_window pr hα0 hα hU0 hU hκp0 hκp F₁ F₂ H hF₁ hF₂ x hE0 hE hΔ hΔ1 hm hgap hh

end QEG.Gravity.VertexForm
