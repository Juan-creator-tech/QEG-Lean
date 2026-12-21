module

public import QEG.PaperI.Rigidity
public import QEG.NaturalityExists

/-!
# Paper I, §3: the carrier metric on the physical quotient, natural density and connection

* Lemma «The physical quotient is a manifold»: `radical_bracket` (the algebraic step: for `X, Y`
  in the radical and `ℒ_X G = 0`, `G([X,Y], Z) = 0`, so the radical is involutive; integrability is
  Frobenius' theorem, cited) and `radical_quotient_nondegenerate` (the descended form on `V/𝒩` is
  nondegenerate).
* Theorem «Bilinear reconstruction»: `polarization_unique`, `constant_on_cosets`, and
  `signature_constant` (the inertia indices of nondegenerate forms are locally constant, cited;
  on a connected stratum the signature is constant).
* Theorem «Complete comparison and exhaustion»: `gram_recovers`, `readout_factors` (with Witt's
  theorem, cited).
* Lemma «Geometric constructions of the carrier are local»: `progressive_local`.
* Proposition «Natural density and connection»: `density_unique`, `no_order_zero_connection`,
  `levi_civita_unique`.
* Lemma «Configuration space»: `tangent_nondegenerate` (part (i)), `dewitt_ratio_free` (part (iii):
  the pointwise bilinear forms on symmetric tensors form a two-parameter family, so a vector-typed
  response needs an unrecorded selector).
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

/-! ## The physical quotient -/

section Quotient

/-- **The radical is involutive (algebraic step).** With the Lie derivative of a `(0,2)` tensor,
`(ℒ_X G)(Y,Z) = X·G(Y,Z) − G([X,Y],Z) − G(Y,[X,Z])`, if `Y` is in the radical (`G(Y,·) = 0`,
hence `X·G(Y,Z) = X·0 = 0`) and `ℒ_X G = 0`, then `G([X,Y],Z) = 0`. -/
theorem radical_bracket {R : Type*} [CommRing R] (XGYZ GXYZ GYXZ LXG : R)
    (hlie : LXG = XGYZ - GXYZ - GYXZ) (hY : GYXZ = 0) (hX0 : XGYZ = 0) (hL : LXG = 0) :
    GXYZ = 0 := by
  rw [hY, hX0, hL] at hlie; linear_combination hlie

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- **The comparison is constant on cosets of the radical.** -/
theorem constant_on_cosets (hB : ∀ u v, B u v = B v u) (v k : V) (hk : k ∈ LinearMap.ker B) :
    B (v + k) (v + k) = B v v := by
  have hk' : ∀ w, B k w = 0 := fun w => by rw [LinearMap.mem_ker.mp hk]; rfl
  simp only [map_add, LinearMap.add_apply, hk', hB v k, add_zero]

/-- **The descended form is nondegenerate**: a class in its radical is represented by a vector
`G`-orthogonal to every vector, that is, by an element of `𝒩`. -/
theorem radical_quotient_nondegenerate (v : V) (hv : ∀ w, B v w = 0) : v ∈ LinearMap.ker B :=
  LinearMap.mem_ker.mpr (LinearMap.ext hv)

end Quotient

/-! ## Bilinear reconstruction and Gram data -/

section Reconstruction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The quadratic comparison determines a unique symmetric carrier.** A symmetric bilinear form
with diagonal `F` is the polarization `G(u,v) = ¼ [F(u+v) − F(u−v)]`. -/
theorem polarization_unique (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG : ∀ u v, G u v = G v u) (u v : V) :
    G u v = (G (u + v) (u + v) - G (u - v) (u - v)) / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hG v u]
  ring

/-- **The Gram matrix recovers the comparison on the span.** -/
theorem gram_recovers {ι : Type*} [Fintype ι] (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : ι → V) (c : ι → ℝ) :
    G (∑ i, c i • v i) (∑ i, c i • v i) = ∑ i, ∑ j, c i * c j * G (v i) (v j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Witt's theorem** (cited): on a nondegenerate finite-dimensional real quadratic space, a
linear isometry between subspaces extends to an isometry of the whole space. -/
def Cited.Witt : Prop :=
  ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ), Gᵀ = G → G.det ≠ 0 →
    ∀ (r : ℕ) (u w : Fin r → Fin n → ℝ),
      (∀ c : Fin r → ℝ, ∑ i, c i • u i = 0 ↔ ∑ i, c i • w i = 0) →
      (∀ i j, u i ⬝ᵥ (G *ᵥ u j) = w i ⬝ᵥ (G *ᵥ w j)) →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * G * A = G ∧ ∀ i, A *ᵥ u i = w i

/-- **Primitive readouts factor through the Gram data.** With Witt's theorem, two families with
the same linear relations and Gram matrix are related by a carrier isometry; a readout invariant
under the carrier isometries therefore takes equal values on them. -/
theorem readout_factors (hW : Cited.Witt) {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hGs : Gᵀ = G)
    (hG : G.det ≠ 0) (R : (Fin r → Fin n → ℝ) → ℝ)
    (hR : ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * G * A = G → ∀ u, R (fun i => A *ᵥ u i) = R u)
    (u w : Fin r → Fin n → ℝ)
    (hrel : ∀ c : Fin r → ℝ, ∑ i, c i • u i = 0 ↔ ∑ i, c i • w i = 0)
    (hgram : ∀ i j, u i ⬝ᵥ (G *ᵥ u j) = w i ⬝ᵥ (G *ᵥ w j)) : R u = R w := by
  obtain ⟨A, hA, hAu⟩ := hW n G hGs hG r u w hrel hgram
  rw [← hR A hA u]
  congr 1
  funext i
  exact hAu i

/-- **Theorem «Complete comparison and exhaustion», the equivalence.** Two finite families have the
same complete comparison (linear relations and Gram matrix) exactly when a carrier isometry carries
one to the other: one direction is Witt's theorem; conversely an isometry of a nondegenerate `G` is
invertible, so it preserves and reflects linear relations, and it preserves the Gram matrix. -/
theorem complete_comparison_iff (hW : Cited.Witt) {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hGs : Gᵀ = G) (hG : G.det ≠ 0) (u w : Fin r → Fin n → ℝ) :
    ((∀ c : Fin r → ℝ, ∑ i, c i • u i = 0 ↔ ∑ i, c i • w i = 0) ∧
      ∀ i j, u i ⬝ᵥ (G *ᵥ u j) = w i ⬝ᵥ (G *ᵥ w j)) ↔
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * G * A = G ∧ ∀ i, A *ᵥ u i = w i := by
  constructor
  · rintro ⟨hrel, hgram⟩; exact hW n G hGs hG r u w hrel hgram
  · rintro ⟨A, hA, hAu⟩
    have hdet : A.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at this
      simp at this; exact hG this.symm
    have hsum : ∀ c : Fin r → ℝ, A *ᵥ (∑ i, c i • u i) = ∑ i, c i • w i := by
      intro c
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, hAu]
    have hinj : Function.Injective (A *ᵥ ·) :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
    refine ⟨fun c => ⟨fun h => by rw [← hsum, h, Matrix.mulVec_zero], fun h => ?_⟩, fun i j => ?_⟩
    · rw [← hsum] at h
      exact hinj (by simp only; rw [h, Matrix.mulVec_zero])
    · rw [← hAu i, ← hAu j]
      conv_lhs => rw [← hA]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]

/-- Congruence of symmetric matrices: `G = Aᵀ G₀ A` with `A` invertible. -/
def Congr {n : ℕ} (G G₀ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧ G = Aᵀ * G₀ * A

theorem Congr.refl {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Congr G G :=
  ⟨1, by simp, by simp⟩

theorem Congr.symm {n : ℕ} {G G₀ : Matrix (Fin n) (Fin n) ℝ} (h : Congr G G₀) : Congr G₀ G := by
  obtain ⟨A, hA, rfl⟩ := h
  refine ⟨A⁻¹, by simpa [det_nonsing_inv] using hA, ?_⟩
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by simpa using hu),
    Matrix.one_mul]

theorem Congr.trans {n : ℕ} {G₁ G₂ G₃ : Matrix (Fin n) (Fin n) ℝ} (h₁ : Congr G₁ G₂)
    (h₂ : Congr G₂ G₃) : Congr G₁ G₃ := by
  obtain ⟨A, hA, rfl⟩ := h₁
  obtain ⟨B, hB, rfl⟩ := h₂
  exact ⟨B * A, by simp [det_mul, hA, hB], by simp [transpose_mul, Matrix.mul_assoc]⟩

/-- **Sylvester's law of inertia, openness** (cited): the congruence class of a nondegenerate
symmetric matrix is open among symmetric matrices (its inertia indices are locally constant). -/
def Cited.InertiaOpen : Prop :=
  ∀ (n : ℕ) (G₀ : Matrix (Fin n) (Fin n) ℝ), G₀ᵀ = G₀ → G₀.det ≠ 0 →
    ∀ᶠ G in nhds G₀, Gᵀ = G → Congr G G₀

/-- **Lemma «Moduli rigidity of grade two», (i): nondegenerate orbits are open.** The congruence
class of a nondegenerate symmetric comparison contains every symmetric comparison close to it
(`Cited.InertiaOpen`, Sylvester's law with the continuity of the eigenvalues). -/
theorem nondegenerate_orbit_open (hI : Cited.InertiaOpen) {n : ℕ} (G₀ : Matrix (Fin n) (Fin n) ℝ)
    (hs : G₀ᵀ = G₀) (hd : G₀.det ≠ 0) :
    ∃ U ∈ nhds G₀, ∀ G ∈ U, Gᵀ = G → Congr G G₀ :=
  ⟨_, hI n G₀ hs hd, fun _ hG => hG⟩

/-- **On a connected nondegenerate stratum the signature is constant**: all values of a
continuous field of nondegenerate symmetric matrices on a connected space are congruent. -/
theorem signature_constant (hI : Cited.InertiaOpen) {n : ℕ} {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (G : X → Matrix (Fin n) (Fin n) ℝ) (hc : Continuous G)
    (hs : ∀ x, (G x)ᵀ = G x) (hd : ∀ x, (G x).det ≠ 0) (x₀ x : X) : Congr (G x) (G x₀) := by
  have hloc : ∀ y, ∀ᶠ z in nhds y, Congr (G z) (G y) := fun y =>
    ((hc.tendsto y).eventually (hI n (G y) (hs y) (hd y))).mono fun z hz => hz (hs z)
  set S := {y | Congr (G y) (G x₀)}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun y hy =>
    (hloc y).mono fun z hz => hz.trans hy
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hloc y] with z hz hzS
    exact hy (hz.symm.trans hzS)
  have hS : S = Set.univ :=
    (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, Congr.refl _⟩)
  have : x ∈ S := hS ▸ Set.mem_univ x
  exact this

end Reconstruction

/-! ## Locality of geometric constructions -/

section Locality

variable {X : Type*} [TopologicalSpace X] {M N : Type*}

/-- A construction from the carrier is *progressive* when the value read at a point is reached
from the comparisons around it: it depends only on the carrier near that point
(Proposition «Consequences», (c)). -/
def Progressive (Nc : (X → M) → X → N) : Prop :=
  ∀ (G G' : X → M) (x : X), (∀ᶠ y in nhds x, G y = G' y) → Nc G x = Nc G' x

/-- **Lemma «Geometric constructions of the carrier are local».** On every open region `U`,
`N[G]|_U` depends only on `G|_U`. -/
theorem progressive_local {Nc : (X → M) → X → N} (hN : Progressive Nc) {U : Set X}
    (hU : IsOpen U) {G G' : X → M} (h : ∀ y ∈ U, G y = G' y) : ∀ x ∈ U, Nc G x = Nc G' x :=
  fun x hx => hN G G' x (Filter.eventually_of_mem (hU.mem_nhds hx) h)

end Locality

/-! ## Natural density and connection -/

section Natural

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open QEG.Naturality

/-- **Proposition «Natural density», (i).** A natural density of order zero that assigns unit
density to a `G`-orthonormal frame `E` (`Eᵀ G E = η`, `|det η| = 1`, `m η = 1`) is `√|det G|`. -/
theorem density_unique (m : Matrix ι ι ℝ → ℝ) (hm : NaturalDensity m) (G E η : Matrix ι ι ℝ)
    (hE : E.transpose * G * E = η) (hη : |η.det| = 1) (hunit : m η = 1) :
    m G = Real.sqrt |G.det| := by
  have h1 : |E.det| * m G = 1 := by rw [← hm, hE, hunit]
  have h2 : E.det ^ 2 * |G.det| = 1 := by
    have := congrArg Matrix.det hE
    rw [det_mul, det_mul, det_transpose] at this
    rw [← hη, ← this, abs_mul, abs_mul, ← sq_abs (E.det)]; ring
  have hE0 : 0 < |E.det| := by
    rcases eq_or_ne E.det 0 with h | h
    · rw [h] at h2; simp at h2
    · exact abs_pos.mpr h
  have hsq : Real.sqrt |G.det| = 1 / |E.det| := by
    rw [Real.sqrt_eq_iff_mul_self_eq (abs_nonneg _) (by positivity)]
    field_simp
    rw [← sq_abs] at h2; linarith
  rw [hsq]; field_simp; linarith

/-- **No natural connection has order zero.** A natural connection operator depending only on
`G_x` would be unchanged by a chart `x = y + ½ B(y,y)`, which fixes `G_x` and shifts every
connection coefficient by `B`. -/
theorem no_order_zero_connection [Nonempty ι] (C : Matrix ι ι ℝ → ι → ι → ι → ℝ)
    (hC : Natural (fun J : Jet ι => C J.g)) : False := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let J : Jet ι := ⟨1, fun _ _ _ => 0⟩
  have hJ : J.Admissible := ⟨by simp [J], by simp [J], fun _ _ _ => rfl⟩
  let B : ι → ι → ι → ℝ := fun _ _ _ => 1
  have h := hC J 1 B hJ (by simp) (fun _ _ _ => rfl)
  rw [transformConn_one] at h
  have hg : (transformJet 1 B J).g = J.g := by simp [transformJet]
  simp only [hg] at h
  have := congrFun (congrFun (congrFun h i) i) i
  simp [B] at this

/-- **Proposition «Natural density and connection», (ii).** The unique natural first-order
connection is Levi-Civita. -/
theorem levi_civita_unique :
    Natural (leviCivita (ι := ι)) ∧
      ∀ C : Jet ι → ι → ι → ι → ℝ, Natural C → ∀ J : Jet ι, J.Admissible → C J = leviCivita J :=
  exists_unique_natural

end Natural

/-! ## The configuration space -/

section Configuration

variable {n : ℕ}

/-- **Lemma «Configuration space», (i).** For a nondegenerate `G` and a symmetric `h`, `G + ε h` is
nondegenerate for small `|ε|`: tangent vectors of the configuration space are symmetric tensors. -/
theorem tangent_nondegenerate (G h : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0) :
    ∀ᶠ ε in nhds (0 : ℝ), (G + ε • h).det ≠ 0 := by
  have hc : Continuous fun ε : ℝ => (G + ε • h).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have : (G + (0 : ℝ) • h).det ≠ 0 := by simpa using hG
  exact hc.continuousAt.eventually_ne this

/-- **Lemma «Configuration space», (i): same signature in a neighbourhood.** A configuration close
to a nondegenerate one is nondegenerate with the same signature (`Cited.InertiaOpen`): along every
tangent line `G + ε h`, `h` symmetric, the values near `ε = 0` are congruent to `G`. -/
theorem tangent_same_signature (hI : Cited.InertiaOpen) (G h : Matrix (Fin n) (Fin n) ℝ)
    (hGs : Gᵀ = G) (hhs : hᵀ = h) (hG : G.det ≠ 0) :
    ∀ᶠ ε in nhds (0 : ℝ), (G + ε • h).det ≠ 0 ∧ Congr (G + ε • h) G := by
  have hc : Continuous fun ε : ℝ => G + ε • h := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (fun ε : ℝ => G + ε • h) 0 = G := by simp
  have hloc := (hc.tendsto 0).eventually (h0 ▸ hI n G hGs hG)
  filter_upwards [tangent_nondegenerate G h hG, hloc] with ε h1 h2
  have h3 := h2 (by rw [transpose_add, transpose_smul, hGs, hhs])
  rw [zero_smul, add_zero] at h3
  exact ⟨h1, h3⟩

/-- **Lemma «Configuration space», (iii).** The pointwise bilinear forms on symmetric tensors
`a tr(G⁻¹hG⁻¹k) + b tr(G⁻¹h) tr(G⁻¹k)` (here at `G = 1`) with different ratios `b/a` are
inequivalent for `D ≥ 2`: they differ on `h = k = E₁₁` against `h = E₁₁`, `k = E₂₂`. No recorded
datum fixes the ratio, so a vector-typed response would need an unrecorded selector. -/
theorem dewitt_ratio_free (hn : 2 ≤ n) (a b a' b' : ℝ) (ha : a ≠ 0)
    (hsame : ∀ h k : Matrix (Fin n) (Fin n) ℝ,
      a' * (h * k).trace + b' * h.trace * k.trace = a * (h * k).trace + b * h.trace * k.trace) :
    a' = a ∧ b' = b := by
  have i0 : (0 : ℕ) < n := by omega
  have i1 : (1 : ℕ) < n := by omega
  set e0 : Fin n := ⟨0, i0⟩
  set e1 : Fin n := ⟨1, i1⟩
  have hne : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
  have h1 := hsame (Matrix.single e0 e0 1) (Matrix.single e1 e1 1)
  have h2 := hsame (Matrix.single e0 e0 1) (Matrix.single e0 e0 1)
  have t1 : (Matrix.single e0 e0 (1 : ℝ) * Matrix.single e1 e1 1).trace = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, hne, hne.symm]
  have t2 : (Matrix.single e0 e0 (1 : ℝ) * Matrix.single e0 e0 1).trace = 1 := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  have t3 : (Matrix.single e0 e0 (1 : ℝ)).trace = 1 := by simp [Matrix.trace, Matrix.single_apply]
  have t4 : (Matrix.single e1 e1 (1 : ℝ)).trace = 1 := by simp [Matrix.trace, Matrix.single_apply]
  rw [t1, t3, t4] at h1
  rw [t2, t3] at h2
  exact ⟨by linarith, by linarith⟩

end Configuration

section Relabelling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open QEG.Naturality

/-- The lowered Christoffel symbol: `Σ_ρ G_{νρ} Γ^ρ_{μσ} = ½(∂_μ G_{νσ} + ∂_σ G_{νμ} − ∂_ν G_{μσ})`. -/
theorem lower_leviCivita (J : Jet ι) (hJ : J.Admissible) (ν μ σ : ι) :
    ∑ ρ, J.g ν ρ * leviCivita J ρ μ σ =
      (1 / 2) * (J.dg μ ν σ + J.dg σ ν μ - J.dg ν μ σ) := by
  have hu : IsUnit J.g.det := isUnit_iff_ne_zero.mpr hJ.2.1
  unfold leviCivita
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ τ, ∑ ρ, J.g ν ρ * ((1 / 2) * (J.g⁻¹ ρ τ * (J.dg μ τ σ + J.dg σ τ μ - J.dg τ μ σ))) =
      (1 / 2) * ((J.g * J.g⁻¹) ν τ * (J.dg μ τ σ + J.dg σ τ μ - J.dg τ μ σ)) := fun τ => by
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  simp only [key, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
  simp

/-- **Lemma «Configuration space», (ii).** The variation of `G` generated by the flow of `ξ`,
`(ℒ_ξ G)_{μν} = ξ^ρ ∂_ρ G_{μν} + G_{ρν} ∂_μ ξ^ρ + G_{μρ} ∂_ν ξ^ρ`, equals
`∇_μ ξ_ν + ∇_ν ξ_μ` for the Levi-Civita connection. -/
theorem lie_derivative_metric (J : Jet ι) (hJ : J.Admissible) (ξ : ι → ℝ) (dξ : ι → ι → ℝ)
    (μ ν : ι) :
    (∑ ρ, (ξ ρ * J.dg ρ μ ν + J.g ρ ν * dξ μ ρ + J.g μ ρ * dξ ν ρ)) =
      (∑ ρ, J.g ν ρ * (dξ μ ρ + ∑ σ, leviCivita J ρ μ σ * ξ σ)) +
        ∑ ρ, J.g μ ρ * (dξ ν ρ + ∑ σ, leviCivita J ρ ν σ * ξ σ) := by
  have hs : ∀ a b, J.g a b = J.g b a := fun a b => by
    have := congrFun (congrFun hJ.1 a) b; simpa [Matrix.transpose_apply] using this.symm
  have l1 : ∑ ρ, J.g ν ρ * (∑ σ, leviCivita J ρ μ σ * ξ σ) =
      ∑ σ, (1 / 2) * (J.dg μ ν σ + J.dg σ ν μ - J.dg ν μ σ) * ξ σ := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← lower_leviCivita J hJ ν μ σ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have l2 : ∑ ρ, J.g μ ρ * (∑ σ, leviCivita J ρ ν σ * ξ σ) =
      ∑ σ, (1 / 2) * (J.dg ν μ σ + J.dg σ μ ν - J.dg μ ν σ) * ξ σ := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← lower_leviCivita J hJ μ ν σ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hsym : ∀ k a b, J.dg k a b = J.dg k b a := hJ.2.2
  have e1 : ∑ ρ, ξ ρ * J.dg ρ μ ν =
      (∑ σ, (1 / 2) * (J.dg μ ν σ + J.dg σ ν μ - J.dg ν μ σ) * ξ σ) +
        ∑ σ, (1 / 2) * (J.dg ν μ σ + J.dg σ μ ν - J.dg μ ν σ) * ξ σ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hsym σ ν μ]; ring
  have e2 : ∑ ρ, J.g ρ ν * dξ μ ρ = ∑ ρ, J.g ν ρ * dξ μ ρ :=
    Finset.sum_congr rfl fun ρ _ => by rw [hs]
  simp only [mul_add, Finset.sum_add_distrib, l1, l2, e1, e2]
  ring

end Relabelling

/-- **Lemma «Refinement dilation of carrier states», `σ_λ G = λ² G`.** Dilating every increment by
`λ` replaces the comparison `F` by `v ↦ F(λv)`; since `F(tv) = t²F(v)` (quadratic comparison), the
metric reconstructed by polarization, `G(u, v) = ¼[F(u+v) − F(u−v)]`, becomes `λ²G`. -/
theorem refinement_dilation_metric {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℝ)
    (hF : ∀ (t : ℝ) v, F (t • v) = t ^ 2 * F v) (lam : ℝ) (u v : E) :
    (1 / 4) * (F (lam • (u + v)) - F (lam • (u - v))) =
      lam ^ 2 * ((1 / 4) * (F (u + v) - F (u - v))) := by
  rw [hF, hF]; ring

end QEG.PaperI
