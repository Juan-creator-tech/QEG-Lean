module

public import QEG

@[expose] public section

/-!
# The unification master theorem

One statement that collects the results of the formalization of the unification paper, from the
principle of generation to the Einstein–Maxwell closure of the carrier and its static readings.
Every hypothesis is visible in the statement. The principle enters as `Physical` (fixed by every
automorphism of the recorded data), as `Generated`/`Forced` (produced by a label-free rule from the
records), as the minimal-closure rule `ClosureGrading.Primitive` and as invariance at the stages of
the frame substrate. The blocks (labelled in the statement) that carry the principle are 1
(`Physical`), 11 (`Physical`), 12 (`LabelFree`), 13 (`Physical`), 15–16 (minimal closure and
admissibility at the frame substrate, `Forced`) and 21 (frame substrate); the others are proved
from the data of their statements. No axiom is declared.

1. **Metric** (`Physical`, clause 1). A physical comparison in the pair grade is the diagonal of
   a symmetric bilinear form.
2. **Dimension** (clause 2). A persistent same-datum return exists exactly in transverse
   dimension two.
3. **Two readings** (clauses 3, 14, 17, 23). The strain has weight two and the radiative
   connection weight one, derived on `Sym²₀(ℝ²)` and on `ℋ_ph(k₀)`; no nonzero map between the
   planes commutes with the rotations; the joint operator is the second variation of the total
   action at the phase vacuum, with the phase action the selected Lorentz-invariant quadratic form
   in `f`; the homogeneity of the phase action and its Maxwell form on the plane wave are derived
   from the selected form, the mixed blocks vanish, the phase block is the second variation of the
   Maxwell density, and its radiative
   content is `ℋ_TT ⊕ ℋ_ph` of dimension `2 + 2`; every invariant quadratic form on
   `ℋ_TT ⊕ ℋ_ph` has no mixed block and one relative parameter.
4. **Phase circle and bundle** (clauses 4, 11, 12, 22). The circles of all future null rays are
   identified by rotations with the same angle, independently of the rotation, and form one circle;
   no phase origin is physical (`Physical`); regional frames induced naturally by Lorentz frames give
   the cocycle of a principal `U(1)` bundle, the frame dependence is a character of `SO⁺(1,3)`,
   hence trivial, and the bundle is a product.
5. **Off-shell comparisons** (clause 13). With the admissible values physical at a stage whose
   automorphisms realize the changes of phase frame, every connection is admissible.
6. **Grading by derivatives** (clauses 15, 16, 21; minimal closure and the frame substrate).
   Grade two is the first closed grade, intrinsically; a primitive admissible response has only
   the monomials `R` and `f f`; the cosmological coefficient is forced to zero; no Lorentz invariant
   is linear in `f` or `∇f`; with Weyl's theorem the linear curvature invariants are multiples of
   `R`; the quadratic invariants of `f` are `f²` and `ff̃`.
7. **One modulus** (clause 5): the carrier form is `κ K̂` because the bare return reads the
   same datum, by the selector clause of the principle, and its tensor and phase blocks carry the same `κ`; the mixed metric–phase Hessian
   of `S₀(G) + S₂(G, a)` vanishes at `f = 0` (clause 17).
8. **Field equations** (clauses 6–9). Maxwell on a general metric and conservation of the
   current; linearized Einstein, with the phase stress as source; the Hilbert source is the phase
   stress; exclusion of curvature-squared terms except Gauss–Bonnet. The selected phase density is
   the Maxwell density of modulus `Z = -2 q₃₃` plus a Levi-Civita term, which leaves the field
   equations unchanged on any metric (clause 25).
9. **One source, one quantum** (clauses 7, 18, 19). On Maxwell's equations `c Z_ph ∇_μ 𝔗^μ{}_ν`
   is the Lorentz force density `c ħ 𝔧^ρ f_{νρ}`; one
   coupling `-κ_g/2c` for all sector sources; a rotation-invariant form on the radiative content
   splits into its block restrictions; every sector has the action unit `ħ` of the carrier.
10. **Static readings** (clauses 10, 20). `K_e = κ/15`, `𝒢 = 9/κ`, `𝒢 K_e = 3/5`, for any unit
    shear and any unit volume change.
-/

namespace QEG

open QEG.Unification QEG.PaperII MeasureTheory QEG.Unification.Grading Matrix

/-- **The unification master theorem.** -/
theorem unification_master :
    -- 1. metric from the principle of generation
    (∀ (W : Type) [AddCommGroup W] [Module ℚ W] (S : Stage (W ≃ₗ[ℚ] W)),
      (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) ∈ S.Aut →
      ∀ (F : W → ℝ), Physical S F → F 0 = 0 → (∀ z u v w, thirdDiffQ F z u v w = 0) →
      ∃ B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, F v = B v v) ∧
        (∀ (t : ℚ) v, F (t • v) = t ^ 2 * F v) ∧
        (∀ u v, (F (u + v) - F (u - v)) / 4 = B u v)) ∧
    -- 2. persistent return exactly in transverse dimension two (D = 4)
    (∀ n : ℕ, Substrate.PersistentReturn n ↔ n = 2) ∧
    -- 3. two independent readings
    (∀ L : ℂ →ₗ[ℝ] ℂ, (∀ θ z, L (rot 2 θ z) = rot 1 θ (L z)) → L = 0) ∧
    (∀ B₂ B₁ X : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ,
      (∀ z w, B₂ z w = B₂ w z) → (∀ z w, B₁ z w = B₁ w z) →
      (∀ θ z w, B₂ (rot 2 θ z) (rot 2 θ w) = B₂ z w) →
      (∀ θ z w, B₁ (rot 1 θ z) (rot 1 θ w) = B₁ z w) →
      (∀ θ z w, X (rot 2 θ z) (rot 1 θ w) = X z w) →
      X = 0 ∧ ∃ κ₂ κ₁ : ℝ, (∀ z w, B₂ z w = κ₂ * eucl z w) ∧ (∀ z w, B₁ z w = κ₁ * eucl z w)) ∧
    -- 4. the phase bundle
    (∀ (G P : Type) [AddGroup G] [AddTorsor G P] (g : G), g ≠ 0 → ∀ o : P, g +ᵥ o ≠ o) ∧
    (∀ (X ι G P : Type) [AddGroup G] [AddTorsor G P] (σ : ι → X → P) (i j k : ι) (x : X),
      transition (G := G) σ j k x + transition σ i j x = transition σ i k x) ∧
    (∀ (A : Type) [CommGroup A] (φ : Lorentz.LorH →* A), ∀ g : Lorentz.LorH, φ g = 1) ∧
    -- 5. one modulus for the tensor and phase blocks: the bare return reads the same datum by the
    -- selector clause (no physical observable distinguishes the returned reading from the
    -- recorded datum), so the carrier form is `κ K̂`
    (∀ (G : Type) [Group G] (S : Stage G) (V W₁ W₂ : Type) [AddCommGroup V] [Module ℝ V]
      [MulAction G V] [AddCommGroup W₁] [Module ℝ W₁]
      [AddCommGroup W₂] [Module ℝ W₂] (h g : V ≃ₗ[ℝ] V) (κ : ℝ), (∀ v : V, Physical S v) →
      (∀ v, ∀ o : V → Prop, InvariantFun S o → (o (h.symm (κ • g v)) ↔ o v)) →
      ∀ (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ιT : W₁ →ₗ[ℝ] V) (ιP : W₂ →ₗ[ℝ] V),
      (P.comp h.toLinearMap).compl₁₂ ιT ιT = κ • (P.comp g.toLinearMap).compl₁₂ ιT ιT ∧
      (P.comp h.toLinearMap).compl₁₂ ιP ιP = κ • (P.comp g.toLinearMap).compl₁₂ ιP ιP ∧
      (∀ (κ' : ℝ) (Kb : LinearMap.BilinForm ℝ W₁), (P.comp g.toLinearMap).compl₁₂ ιT ιT = Kb →
        Kb ≠ 0 → (P.comp h.toLinearMap).compl₁₂ ιT ιT = κ' • Kb → κ' = κ) ∧
      (∀ (κ' : ℝ) (Kb : LinearMap.BilinForm ℝ W₂), (P.comp g.toLinearMap).compl₁₂ ιP ιP = Kb →
        Kb ≠ 0 → (P.comp h.toLinearMap).compl₁₂ ιP ιP = κ' • Kb → κ' = κ)) ∧
    -- 6. Maxwell on a general metric, and conservation of the current
    (∀ {s : (Fin 4 → ℝ) → ℝ} {Wm : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
      {J a : Fin 4 → (Fin 4 → ℝ) → ℝ},
      ContDiff ℝ 1 s → (∀ μ ν, ContDiff ℝ 1 (Wm μ ν)) → (∀ μ ν x, Wm μ ν x = Wm ν μ x) →
      (∀ ν, ContDiff ℝ 2 (a ν)) → (∀ ν, Continuous (J ν)) →
      ((∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) →
          (∀ ν, HasCompactSupport (φ ν)) → deriv (vDeltaS (curvedC s Wm) J a φ) 0 = 0) ↔
        ∀ ν x, ∑ μ, dd (fdens s Wm a μ ν) μ x = J ν x)) ∧
    (∀ {s : (Fin 4 → ℝ) → ℝ} {Wm : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
      {J a : Fin 4 → (Fin 4 → ℝ) → ℝ},
      ContDiff ℝ 2 s → (∀ μ ν, ContDiff ℝ 2 (Wm μ ν)) → (∀ ν, ContDiff ℝ 3 (a ν)) →
      (∀ ν x, ∑ μ, dd (fdens s Wm a μ ν) μ x = J ν x) →
      ∀ x, ∑ ν, dd (J ν) ν x = 0) ∧
    -- 7. covariant divergence of an antisymmetric tensor
    (∀ {g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}, LorentzField g →
      ∀ (F : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ), (∀ μ ν, Differentiable ℝ (F μ ν)) →
      (∀ μ ν x, F μ ν x = - F ν μ x) → ∀ (ν : Fin 4) (x : Fin 4 → ℝ),
      sqrtDet g x * ((∑ μ, dd (F μ ν) μ x)
          + (∑ μ, ∑ l, chris (invMet g x) (dgAt g x) μ μ l * F l ν x)
          + (∑ μ, ∑ l, chris (invMet g x) (dgAt g x) ν μ l * F μ l x))
        = ∑ μ, dd (fun y => sqrtDet g y * F μ ν y) μ x) ∧
    -- 8. divergence of the phase stress
    (∀ {g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}, LorentzField g →
      ∀ {a : Fin 4 → (Fin 4 → ℝ) → ℝ}, (∀ ν, ContDiff ℝ 2 (a ν)) →
      ∀ (x : Fin 4 → ℝ) (ν : Fin 4),
      ∑ μ, dd (Td g a μ ν) μ x =
        (∑ ρ, (∑ μ, dd (fd g a μ ρ) μ x) * curv a ν ρ x)
          + (1 / 2) * sqrtDet g x * ∑ α, ∑ β, dgAt g x ν α β *
              ThetaA (invMet g x) (fun i j => curv a i j x) α β) ∧
    -- 9. Einstein: linearized field equations, and exclusion of curvature-squared terms
    (∀ {J h : Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ},
      (∀ b, ContDiff ℝ 2 (h b)) → (∀ μ ν, h (ν, μ) = h (μ, ν)) → (∀ b, Continuous (J b)) →
      ((∀ φ : Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ b, ContDiff ℝ (⊤ : ℕ∞) (φ b)) →
          (∀ b, HasCompactSupport (φ b)) → deriv (qDeltaS Cfp J h φ) 0 = 0) ↔
        ∀ μ ν x, -2 * FP.η μ * FP.η ν * FP.G1 (D2 h x) μ ν = J (μ, ν) x)) ∧
    -- Einstein with the phase stress as source: the first variation of the phase action is the
    -- phase stress, and with it as linear coupling the metric equation is linearized Einstein
    (∀ (Zc κc : ℝ) {f : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}, Continuous f →
      (∀ x, (f x)ᵀ = -f x) → ∀ {h : Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ},
      (∀ b, ContDiff ℝ 2 (h b)) → (∀ μ ν, h (ν, μ) = h (μ, ν)) →
      (∀ δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, Continuous δ → (∀ x, (δ x)ᵀ = δ x) →
        HasCompactSupport δ →
        HasDerivAt (phaseDeltaS Zc (fun _ => flatG) δ f)
          (∫ x, ∑ b : Fin 4 × Fin 4, δ x b.1 b.2 * phaseSource Zc flatG (f x) b) 0) ∧
      ((∀ φ : Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ b, ContDiff ℝ (⊤ : ℕ∞) (φ b)) →
          (∀ b, HasCompactSupport (φ b)) →
          deriv (qDeltaS Cfp (fun b x => -(κc * phaseSource Zc flatG (f x) b)) h φ) 0 = 0) ↔
        ∀ μ ν x, 2 * FP.η μ * FP.η ν * FP.G1 (D2 h x) μ ν =
          κc * phaseSource Zc flatG (f x) (μ, ν))) ∧
    -- the Hilbert source is the phase stress whose divergence is the Lorentz force density
    (∀ (Zc : ℝ) (G F : Matrix (Fin 4) (Fin 4) ℝ), Gᵀ = G → Fᵀ = -F → ∀ b : Fin 4 × Fin 4,
      phaseSource Zc G F b = (Zc / 2) * (TdM (Real.sqrt |G.det|) G⁻¹ F * G⁻¹) b.2 b.1) ∧
    (∀ (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ)
      (μ ν : Fin 4), Td g a μ ν y = TdM (sqrtDet g y) (Matrix.of fun i j => invMet g y i j)
        (Matrix.of fun i j => curv a i j y) μ ν) ∧
    (∀ (a b c ζ U : ℝ) (S₂ : (Fin 4 → ℝ) → (Fin 4 → Fin 4 → ℝ) → ℝ),
      (∀ (l : ℝ) k h, S₂ (l • k) h = l ^ 2 * S₂ k h) →
      (∀ k (h : Fin 4 → Fin 4 → ℝ), (∀ i j, h i j = h j i) →
        ζ * S₂ k h + (a * GB.QR2 k h + b * GB.QRic k h + c * GB.QRiem k h) = U * S₂ k h) →
      ∃ t : ℝ, a = t ∧ b = -4 * t ∧ c = t) ∧
    -- 10. the static constants
    (∀ {κ : ℝ}, κ ≠ 0 → (κ * comparison SE)⁻¹ * (κ * comparison Sph) = 3 / 5) ∧
    -- 11. no phase origin is physical
    (∀ (G O H : Type) [AddGroup G] [Nontrivial G] [AddTorsor G O] [Group H] [MulAction H O]
      (S : Stage H) (ρ : Multiplicative G →* H), (∀ t, ρ t ∈ S.Aut) →
      (∀ (t : Multiplicative G) (o : O), ρ t • o = Multiplicative.toAdd t +ᵥ o) →
      ∀ o : O, ¬ Physical S o) ∧
    -- 12. the phase bundle glued from regional frames produced from Lorentz frames by a
    -- label-free rule (`QEG.Readings.LabelFree`) is trivial: the frame dependence is a character
    -- of `SO⁺(1,3)`, hence trivial
    (∀ (ι B : Type) [TopologicalSpace B] (O Fr : B → Type)
      [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)] [∀ x, MulAction Lorentz.LorH (Fr x)]
      [∀ x, MulAction Lorentz.LorH (O x)],
      (∀ x (e e' : Fr x), ∃ Λ : Lorentz.LorH, Λ • e = e') →
      (∀ x (Λ : Lorentz.LorH) (t : AddCircle (2 * Real.pi)) (o : O x),
        Λ • (t +ᵥ o) = t +ᵥ Λ • o) →
      ∀ (φ : ∀ x, Fr x → O x),
      (∀ x, QEG.Readings.LabelFree (G := Lorentz.LorH) (fun e => some (φ x e))) →
      ∀ (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O) (E : ι → ∀ x, Fr x),
      (∀ i x, F.σ i x = φ x (E i x)) →
      (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧
        Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace)) ∧
    -- 13. every connection is admissible off shell (admissible values physical at a stage whose
    -- automorphisms realize the changes of phase frame)
    (∀ (H : Type) [Group H] [MulAction H (Fin 4 → ℝ)] (S : Stage H)
      (A : (Fin 4 → ℝ) → Set (Fin 4 → ℝ)), (∀ x, (A x).Nonempty) →
      (∀ x, @Physical H _ (Set (Fin 4 → ℝ)) Set.mulActionSet S (A x)) →
      (∀ θ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → ∀ x, ∃ g ∈ S.Aut,
        ∀ v, g • v = fun l => v l + dd θ l x) →
      ∀ (a : Fin 4 → (Fin 4 → ℝ) → ℝ) x, (fun l => a l x) ∈ A x) ∧
    -- 14. the two radiative planes: weights, independence, dimension
    (∀ θ (s : sym0), sym0Equiv (rotS θ s) = rot 2 θ (sym0Equiv s)) ∧
    (∀ θ (x : Hph), vecEquiv (polEquiv.symm (rotPh θ x)) = rot 1 θ (vecEquiv (polEquiv.symm x))) ∧
    (∀ L : sym0 →ₗ[ℝ] Hph, (∀ θ s, L (rotS θ s) = rotPh θ (L s)) → L = 0) ∧
    Module.finrank ℝ Hrad = 4 ∧
    -- 15. minimal closure in the grading by derivatives, with its intrinsic closed grade two:
    -- a primitive admissible response has only the monomials `R` and `f f`
    (∀ (n : ℕ) (hn : 1 ≤ n), QEG.Principle.FirstAdmissible n 2 ∧
      (∀ k, QEG.Principle.FirstAdmissible n k → k = 2) ∧
      ∀ (w : Mon → ℤ) (L₀ : Resp w) (m₀ : Mon) (h0 : L₀ m₀ ≠ 0) (hw : w m₀ ≠ 0) (L : Resp w),
        (QEG.Principle.derivClosureFrame hn L₀ h0 hw).Primitive L →
        QEG.Principle.AdmResp n L → ∀ m : Mon, L m ≠ 0 →
          m.factors = [.curv 0] ∨ m.factors = [.phase 0, .phase 0]) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (w : Mon → ℤ) (hw : w mFF ≠ 0),
      let L₀ : Resp w := fun m => if m = mFF then 1 else 0
      ∃ h0 : L₀ mFF ≠ 0, (QEG.Principle.derivClosureFrame hn L₀ h0 hw).Primitive L₀ ∧
        QEG.Principle.AdmResp n L₀) ∧
    -- 16. the grades up to two
    (∀ (R : Type) [MulAction ℝˣ R] (r : R), (∀ k ∈ Units.posSubgroup ℝ, k • r = r) →
      QEG.Principle.Forced (QEG.Readings.stageOf ℝˣ r) (fun _ : Cosmo => True) (⟨0⟩ : Cosmo)) ∧
    (∀ L : T3 →ₗ[ℝ] ℝ, (∀ Λ, (Λ = rot2 ∨ Λ = lb) → ∀ T, L (act3 Λ T) = L T) → L = 0) ∧
    (∀ (R : T4), AlgCurv R → ∀ x₁ x₂ x₃ x₄ : ℝ,
      x₁ * contr₁ R + x₂ * contr₂ R + x₃ * contr₃ R + x₄ * contr₄ R = (x₂ - x₃) * scal R) ∧
    -- 17. one relative parameter on the radiative content `ℋ_TT ⊕ ℋ_ph`, and the mixed Hessian
    -- of the total action
    (∀ Q : Hrad →ₗ[ℝ] Hrad →ₗ[ℝ] ℝ, (∀ x y, Q x y = Q y x) →
      (∀ θ x y, Q (rotRad θ x) (rotRad θ y) = Q x y) → (∃ s s' : sym0, Q (s, 0) (s', 0) ≠ 0) →
      (∀ s p, Q (s, 0) (0, p) = 0) ∧ ∃ κ₂ : ℝ, κ₂ ≠ 0 ∧ ∃! r : ℝ, ∀ x y : Hrad,
        Q x y = κ₂ * (eucl (sym0Equiv x.1) (sym0Equiv y.1) +
          r * eucl (phEquiv x.2) (phEquiv y.2))) ∧
    (∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
      (S₀ : E → ℝ) (S₂ : E → F → ℝ), (∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) →
      ∀ (G u : E) (v : F),
        deriv (fun s : ℝ => deriv (fun t : ℝ => S₀ (G + s • u) + S₂ (G + s • u) (t • v)) 0) 0
          = 0) ∧
    -- 18. on Maxwell's equations (from the phase action with current `𝔧`) the covariant
    -- divergence of the phase stress `c Z_ph 𝔗`, `Z_ph = ħ/(4πα)`, is the Lorentz force density;
    -- `α` is the coupling of the charged return ruler of Paper IV, derived there
    (∀ {g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}, LorentzField g →
      ∀ {a : Fin 4 → (Fin 4 → ℝ) → ℝ}, (∀ ν, ContDiff ℝ 2 (a ν)) →
      ∀ {ħ c : ℝ}, ∀ (𝔧 : Fin 4 → (Fin 4 → ℝ) → ℝ),
      ContDiff ℝ 1 (sqrtDet g) → (∀ μ ν, ContDiff ℝ 1 (fun y => invMet g y μ ν)) →
      (∀ ν, Continuous (𝔧 ν)) →
      (∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) →
        (∀ ν, HasCompactSupport (φ ν)) →
        deriv (vDeltaS (curvedC (sqrtDet g) (fun i j y => invMet g y i j))
          (fun ν y => 4 * Real.pi * QEG.Principle.alphaQEG * 𝔧 ν y) a φ) 0 = 0) →
      ∀ (x : Fin 4 → ℝ) (ν : Fin 4),
      c * (ħ / (4 * Real.pi * QEG.Principle.alphaQEG)) * (∑ μ, dd (Td g a μ ν) μ x -
          ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x) =
        c * ħ * ∑ ρ, 𝔧 ρ x * curv a ν ρ x) ∧
    -- 19. one source, one symplectic form, one action unit
    (∀ (ι C V : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [AddCommGroup V] [Module ℝ V]
      (s : Finset ι) (S : ι → C → ℝ) (T : ι → V) (P : V →ₗ[ℝ] (C →L[ℝ] ℝ)) (Gb h : C)
      (κg c : ℝ), (∀ i ∈ s, HasFDerivAt (S i) (-(1 / (2 * c)) • P (T i)) Gb) →
      HasDerivAt (fun ε : ℝ => ∑ i ∈ s, S i (Gb + ε • (κg • h)))
        (-(κg / (2 * c)) * P (∑ i ∈ s, T i) h) 0) ∧
    (∀ ω : LinearMap.BilinForm ℝ Hrad,
      (∀ θ (p q : Hrad), ω (rotS θ p.1, rotPh θ p.2) (rotS θ q.1, rotPh θ q.2) = ω p q) →
      ∀ p q : Hrad, ω p q =
        ω.compl₁₂ (LinearMap.inl ℝ sym0 Hph) (LinearMap.inl ℝ sym0 Hph) p.1 q.1 +
          ω.compl₁₂ (LinearMap.inr ℝ sym0 Hph) (LinearMap.inr ℝ sym0 Hph) p.2 q.2) ∧
    (∀ (Z W : Type) [AddCommGroup Z] [AddCommGroup W] (π : Z × ℝ → ℂ) (ι : W →+ Z) (ħ ħs : ℝ),
      0 < ħ → 0 < ħs → (∀ A : ℝ, π (0, A) = Complex.exp (Complex.I * ((A / ħ : ℝ) : ℂ))) →
      (∀ A : ℝ, restrictRep π ι (0, A) = Complex.exp (Complex.I * ((A / ħs : ℝ) : ℂ))) →
      ħs = ħ) ∧
    -- 20. the static readings, for any unit shear and any unit volume change: the Hooke
    -- stiffnesses of the two blocks, the energy monopole a force (its law reads a compliance) and
    -- the charge a prescribed flux (its law reads a stiffness), so `𝒢 = 1/K_E` is derived
    (∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
      [InnerProductSpace ℝ W] {κ : ℝ}, κ ≠ 0 → ∀ (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ),
      (Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2) →
      (Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) → ∀ Ke KE : ℝ,
      (∀ q : ℝ, κ * comparison (q • Ssh) = Ke * q ^ 2) →
      (∀ q : ℝ, κ * comparison (q • Svol) = KE * q ^ 2) →
      ∀ (L : V →ₗ[ℝ] V), (∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) →
      (∃ w, inner ℝ (L w) w ≠ 0) → ∀ 𝒢 : ℝ,
      (∀ u₁ u₂ J₁ J₂ w₂ : V, KE • L u₁ = J₁ → KE • L u₂ = J₂ → L w₂ = J₂ →
        forceEnergy KE L (J₁ + J₂) (u₁ + u₂) - forceEnergy KE L J₁ u₁ -
          forceEnergy KE L J₂ u₂ = -𝒢 * inner ℝ J₁ w₂) →
      (∃ D : W, D ≠ 0) → ∀ Kc : ℝ,
      (∀ D₁ D₂ : W, fluxEnergy Ke (D₁ + D₂) - fluxEnergy Ke D₁ - fluxEnergy Ke D₂ =
        Kc * inner ℝ D₁ D₂) →
      Kc = κ / 15 ∧ 𝒢 = 9 / κ ∧ 𝒢 * Kc = 3 / 5) ∧
    -- 21. the invariants of grades one and two under the Lorentz automorphisms of every stage
    -- of spacetime frames after the first change
    (∀ n : ℕ, 1 ≤ n →
      (∀ L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ,
        QEG.Principle.LorentzStageInv n (fun t : QEG.Principle.Tensor2 => L t.A) →
        ∀ f : Matrix (Fin 4) (Fin 4) ℝ, fᵀ = -f → L f = 0) ∧
      (∀ L : T3 →ₗ[ℝ] ℝ,
        QEG.Principle.LorentzStageInv n (fun t : QEG.Principle.Tensor3 => L t.T) → L = 0) ∧
      (QEG.Principle.WeylFFT4 n → ∀ L : QEG.Principle.TN 4 →ₗ[ℝ] ℝ,
        QEG.Principle.LorentzStageInv n (fun t : QEG.Principle.TensorN 4 => L t.T) →
        ∃ c : ℝ, ∀ R : T4, AlgCurv R → L (QEG.Principle.toN R) = c * scal R) ∧
      (∀ q : Matrix (Fin 6) (Fin 6) ℝ, (∀ a b, q a b = q b a) →
        QEG.Principle.LorentzStageInv2 n (fun t : QEG.Principle.Tensor2 => quad q (coords t.A)) →
        ∀ f : Matrix (Fin 4) (Fin 4) ℝ, fᵀ = -f →
          quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
            - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2))) ∧
    -- 22. Lemma 4.1 (i) on the rays: positive rescaling, identification of the circles by a
    -- rotation, independence of the rotation, one circle
    (∀ (v : Fin 3 → ℝ) (l : ℝ), 0 < l → RayCircle.dirOf (l • v) = RayCircle.dirOf v) ∧
    (∀ (R R' : QEG.Principle.SO 3) (n n' : Fin 3 → ℝ),
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ n = n' → (R' : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ n = n' →
      ∀ (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ),
        RayCircle.conjR R (RayCircle.circleOp n θ (RayCircle.conjR R⁻¹ X)) =
          RayCircle.conjR R' (RayCircle.circleOp n θ (RayCircle.conjR R'⁻¹ X))) ∧
    (∀ u v : QEG.PaperIV.ChargedFactors.UnitInc, ∃ R : QEG.Principle.SO 3,
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = v.1 ∧ ∀ θ T,
        RayCircle.conjR R (RayCircle.circleOp u.1 θ T) =
          RayCircle.circleOp v.1 θ (RayCircle.conjR R T)) ∧
    -- 23. the radiative content of the joint operator, the second variation of the total action
    -- at the phase vacuum, with the phase action the selected shape of two undifferentiated field
    -- strengths: its homogeneity and its Maxwell form on the plane wave are derived from the
    -- Lorentz invariance of the selected quadratic form, and its Maxwell coefficient is nonzero
    -- because the phase block is the carrier form, `κ ≠ 0` times a nonzero reference block; the
    -- mixed blocks vanish; the metric configurations are symmetric tensors and the metric block is
    -- `κ` times the first variation of a nonzero quadratic action invariant under relabellings,
    -- so its coefficients are Fierz–Pauli and its kernel is the Fierz–Pauli kernel (derived, not
    -- assumed); the phase block is the Maxwell symbol
    (∀ {n : ℕ}, 1 ≤ n → ∀ (S₀ : Joint.SymT → ℝ) (S₂ : Joint.SymT → (Fin 4 → ℝ) → ℝ),
      (∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (Joint.wedge k₀ v))) →
      ∀ (G : Joint.SymT) (q : Matrix (Fin 6) (Fin 6) ℝ),
      (∀ a b, q a b = q b a) →
      QEG.Principle.LorentzStageInv2 n
        (fun t : QEG.Principle.Tensor2 => quad q (coords t.A)) →
      (∀ v, S₂ G v = quad q (coords (Joint.wedge k₀ v))) →
      ∀ (κ : ℝ), κ ≠ 0 → ∀ (Kph : (Fin 4 → ℝ) → ℝ), (∃ v, Kph v ≠ 0) →
      (∀ v, S₂ G v = κ * Kph v) →
      (∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0) →
      (∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0) →
      ∀ {B : Joint.SymT × (Fin 4 → ℝ) →ₗ[ℝ] Joint.SymT × (Fin 4 → ℝ) →ₗ[ℝ] ℝ},
      Joint.IsHessian (Joint.totalAction S₀ S₂) (G, 0) B →
      ∀ (a : Fin 4 → ℝ), a ≠ 0 →
      (∀ (k ξ : QEG.TT.Idx 2 → ℝ) (H : Matrix (QEG.TT.Idx 2) (QEG.TT.Idx 2) ℝ),
        Matrix.transpose H = H →
        QEG.FPGeneral.Lgen (M := QEG.FPGeneral.Gm 2) a k (H + QEG.FPGeneral.gaugeM k ξ) -
          QEG.FPGeneral.Lgen (M := QEG.FPGeneral.Gm 2) a k H -
          QEG.FPGeneral.Lgen (M := QEG.FPGeneral.Gm 2) a k (QEG.FPGeneral.gaugeM k ξ) = 0) →
      (∀ u u' : Joint.SymT, Joint.blk₁ B u u' = κ *
        (QEG.FPGeneral.Lgen (M := QEG.FPGeneral.Gm 2) a (QEG.TT.kl 1)
            (Matrix.of fun μ ν => u.1 μ ν + u'.1 μ ν) -
          QEG.FPGeneral.Lgen (M := QEG.FPGeneral.Gm 2) a (QEG.TT.kl 1) (Matrix.of u.1) -
          QEG.FPGeneral.Lgen (M := QEG.FPGeneral.Gm 2) a (QEG.TT.kl 1) (Matrix.of u'.1))) →
      LinearMap.ker B = Joint.KerFPs.prod Ttr ∧
        Nonempty (((Joint.KerFP (n := 2) 1 ⧸ Joint.GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
        Module.finrank ℝ ((Joint.KerFP (n := 2) 1 ⧸ Joint.GaugeFP 1) × Hph) = 4) ∧
    -- 24. the joint kernel modulo the joint gauge directions is `Hrad`, of dimension `2 + 2`
    (Nonempty (((Joint.KerFP (n := 2) 1 × Ttr) ⧸ (Joint.GaugeFP 1).prod Ngauge) ≃ₗ[ℝ] Hrad) ∧
      Module.finrank ℝ ((Joint.KerFP (n := 2) 1 × Ttr) ⧸ (Joint.GaugeFP 1).prod Ngauge) = 4) ∧
    -- 25. the selected phase density in coordinates: on the flat carrier it is the Maxwell density
    -- of modulus `Z = -2 q₃₃` plus a Levi-Civita term; that term, and any constant term
    -- antisymmetric in the derivative slots on any metric, leaves Maxwell's equations unchanged
    (∀ {n : ℕ}, 1 ≤ n → ∀ (q : Matrix (Fin 6) (Fin 6) ℝ), (∀ a b, q a b = q b a) →
      QEG.Principle.LorentzStageInv2 n
        (fun t : QEG.Principle.Tensor2 => quad q (coords t.A)) →
      (∀ (J a : Fin 4 → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ),
        quad q (coords (fieldAt a x)) - ∑ ν, J ν x * a ν x =
          vDens (addC (curvedC (fun _ => -2 * q 3 3) etaW)
            (topC fun i j k l => 2 * q 0 3 * lc i j k l)) J a x) ∧
      ∀ {J a : Fin 4 → (Fin 4 → ℝ) → ℝ}, (∀ ν, ContDiff ℝ 2 (a ν)) → (∀ ν, Continuous (J ν)) →
        ((∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) →
            (∀ ν, HasCompactSupport (φ ν)) →
            deriv (vDeltaS (addC (curvedC (fun _ => -2 * q 3 3) etaW)
              (topC fun i j k l => 2 * q 0 3 * lc i j k l)) J a φ) 0 = 0) ↔
          ∀ ν x, ∑ μ, dd (fdens (fun _ => -2 * q 3 3) etaW a μ ν) μ x = J ν x)) ∧
    (∀ {s : (Fin 4 → ℝ) → ℝ} {W : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ} {J a : Fin 4 → (Fin 4 → ℝ) → ℝ},
      ContDiff ℝ 1 s → (∀ μ ν, ContDiff ℝ 1 (W μ ν)) → (∀ μ ν x, W μ ν x = W ν μ x) →
      ∀ K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a ρ b σ, K a ρ b σ = - K a σ b ρ) →
      (∀ ν, ContDiff ℝ 2 (a ν)) → (∀ ν, Continuous (J ν)) →
      ((∀ φ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) →
          (∀ ν, HasCompactSupport (φ ν)) →
          deriv (vDeltaS (addC (curvedC s W) (topC K)) J a φ) 0 = 0) ↔
        ∀ ν x, ∑ μ, dd (fdens s W a μ ν) μ x = J ν x)) :=
  ⟨fun _ _ _ S hrev F hF h0 h3 => Master.chainA S hrev F hF h0 h3,
   Substrate.return_iff,
   no_equivariant_two_one,
   invariant_two_parameters,
   fun _ _ _ _ _ hg o => no_recorded_origin hg o,
   fun _ _ _ _ _ _ σ i j k x => transition_cocycle σ i j k x,
   fun _ _ φ => Lorentz.lorentz_char_trivial_subgroup φ,
   fun _ _ S _ _ _ _ _ _ _ _ _ _ h g κ hrec hbare P ιT ιP =>
     common_modulus_bare S h g κ hrec hbare P ιT ιP,
   fun hs hW hWs ha hJ => curved_maxwell_iff hs hW hWs ha hJ,
   fun hs hW ha hmax x => curved_maxwell_current hs hW ha hmax x,
   fun hg F hF hanti ν x => hg.covariant_divergence_antisymm F hF hanti ν x,
   fun hg _ ha x ν => stress_divergence hg ha x ν,
   fun hh hsym hJ => linearized_einstein_iff hh hsym hJ,
   fun Zc κc _ hf hfa _ hh hsym => einstein_phase_source Zc κc hf hfa hh hsym,
   fun Zc G F hG hF b => hilbert_source_eq_stress Zc G F hG hF b,
   Td_eq_TdM,
   fun a b c ζ U S₂ hS H => GB.curvature_squared_excluded a b c ζ U S₂ hS H,
   fun hκ => static_reciprocity hκ,
   fun _ _ _ _ _ _ _ _ S ρ hρ hact o => no_physical_origin S ρ hρ hact o,
   fun _ _ _ _ _ _ _ _ htors hcomm φ hφ F E hσ =>
     phase_bundle_trivial_generated htors hcomm φ hφ F E hσ,
   fun _ _ _ S A hne hphys hshift a x =>
     every_connection_admissible_physical S A hne hphys hshift a x,
   strain_weight_two,
   phase_weight_one,
   no_equivariant_TT_ph,
   radiative_content_dim,
   fun n hn => ⟨QEG.Principle.firstAdmissible_two hn, QEG.Principle.firstAdmissible_unique hn,
     fun _ _ _ _ _ _ hL hadm m hm => QEG.Principle.primitive_einstein_maxwell hn hL hadm m hm⟩,
   fun _ hn _ hw => QEG.Principle.maxwell_response_primitive hn hw,
   fun _ _ _ hr => QEG.Principle.cosmological_forced hr,
   no_linear_invariant_rank3,
   linear_curvature_invariant,
   fun Q hQs hQ hT => radiative_one_relative Q hQs hQ hT,
   fun _ _ _ _ _ _ S₀ S₂ hS G u v => mixed_hessian_zero S₀ S₂ hS G u v,
   fun hg _ ha _ _ 𝔧 hs hWc h𝔧 hEL x ν => action_lorentz_force_qeg hg ha 𝔧 hs hWc h𝔧 hEL x ν,
   fun _ _ _ _ _ _ _ s S T P Gb h κg c hT => one_source s S T P Gb h κg c hT,
   radiative_symplectic_split,
   fun _ _ _ _ π ι ħ ħs hħ hħs hc hs => sector_hbar π ι ħ ħs hħ hħs hc hs,
   fun _ _ _ _ _ _ _ hκ Ssh Svol hsh hvol Ke KE hKe hKE L hL hne 𝒢 hN hW Kc hC =>
     static_readings_derived hκ Ssh Svol hsh hvol Ke KE hKe hKE L hL hne 𝒢 hN hW Kc hC,
   fun _ hn => ⟨fun L hinv f hf => QEG.Principle.lorentz_no_linear_invariant hn L hinv f hf,
     fun L hinv => QEG.Principle.lorentz_no_linear_invariant_rank3 hn L hinv,
     fun hW L hinv => QEG.Principle.frame_linear_curvature hW L hinv,
     fun q hs hinv f hf => QEG.Principle.lorentz_phase_quadratic hn q hs hinv f hf⟩,
   fun v l hl => RayCircle.dirOf_smul v hl,
   RayCircle.circle_identified_indep,
   RayCircle.one_circle_rays,
   fun hn S₀ S₂ hquad G q hs hinv hG κ hκ Kph hK hblock h₀ h₂ _ hB a ha hgauge hmetric =>
     Joint.radiative_joint_gauge hn S₀ S₂ hquad G q hs hinv hG κ hκ Kph hK hblock h₀ h₂ hB
       a ha hgauge hmetric,
   Joint.joint_quotient,
   fun hn q hs hinv => ⟨fun J a x => selected_flat_density hn q hs hinv J a x,
     fun ha hJ => selected_flat_field_iff q ha hJ⟩,
   fun hs hWc hW K hK ha hJ => curved_selected_iff hs hWc hW K hK ha hJ⟩

end QEG
