module

public import QEG.PaperI.TensorPole
public import QEG.PaperI.JointSelection
public import Mathlib.Analysis.Matrix.Normed

/-!
# Paper I: assembly of derived hypotheses (independent audit, rows 3, 5, 9, 14, 17, 27, 32, 45)

* `internality_from_generation`: a constructed operation is a datum of the stage, hence
  equivariant, hence internal (Prop. «Primitive internality and congruence»);
* `extension_quotient`: a coordinate not fixed by the automorphisms changes no response and is
  identified in the quotient (Cor. «Every primitive extension is recorded carrier data»);
* `descent_from_congruence`: the phase of a derived circle descends (Thm. «Primitive faithful
  character»);
* `relative_unit_from_returns`: the relative transformation of two returns is an isometry
  (Cor. «Stage-stability», (ii));
* `readout_invariant_from_construction`: a readout constructed from the comparison is invariant
  under its isometries (Thm. «Complete comparison»);
* `symbol_even_from_minus_one`: the analytic symbol is even (`−1 ∈ O(G)`);
* `source_is_covector`, `sector_source`: Prop. «Canonical cotangent source pairing»;
* `joint_selection`: Thm. «Joint selection», assembled from the return (`square_of_history`) and
  naturality (`commutes_with_rotations`).
-/

@[expose] public section

namespace QEG.PaperI

open QEG Matrix

namespace Carrier

variable (C : Carrier) {n : ℕ}

/-- **Prop. «Primitive internality and congruence», from generation.** An operation constructed at
the stage is a datum of the stage (relabellings act on it by conjugation), so it is fixed by the
automorphisms: it is equivariant, and sends congruent inputs to congruent outputs. -/
theorem internality_from_generation {X Y : Type*} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y)
    (hgen : ∀ g ∈ (C.stage n).Aut, (fun x => g • Φ (g⁻¹ • x)) = Φ) {x y : X}
    (hxy : Congruent (C.stage n) x y) : Congruent (C.stage n) (Φ x) (Φ y) :=
  C.internality Φ ((C.operation_physical_iff Φ).mp hgen) hxy

/-- **Cor. «Every primitive extension is recorded carrier data».** Every response of the stage is
invariant (selector clause), so a coordinate that is not fixed by the automorphisms changes no
response: the responses factor through the quotient by the automorphisms, where congruent values
of the coordinate are identified. -/
theorem extension_quotient {X Y : Type*} [MulAction C.G X] (O : X → Y)
    (hO : InvariantFun (C.stage n) O) :
    ∃ Ō : Quotient (MulAction.orbitRel (C.stage n).Aut X) → Y, ∀ x, O x = Ō (Quotient.mk _ x) := by
  refine ⟨Quotient.lift O (fun a b hab => ?_), fun x => rfl⟩
  obtain ⟨⟨g, hg⟩, rfl⟩ := hab
  exact hO g hg b

/-- **Corollary «Every primitive extension is recorded carrier data», both branches.** A coordinate
`x` is either generated from the record, or it is moved by some automorphism `g` of the complete
data; then every recorded response takes the same value at `x` and `g • x` (the coordinate is
redundant and is quotiented, `extension_quotient`), and a response that would distinguish them is
not a recorded datum (it is excluded). -/
theorem extension_excluded_or_redundant {X Y : Type*} [MulAction C.G X] (x : X) :
    QEG.Readings.Generated C.G (C.record n) x ∨
      ∃ g ∈ (C.stage n).Aut, g • x ≠ x ∧
        (∀ R : X → Y, InvariantFun (C.stage n) R → R (g • x) = R x) ∧
        ∀ R : X → Y, R (g • x) ≠ R x → ¬ InvariantFun (C.stage n) R := by
  rcases C.extension_recorded (n := n) x with ⟨g, hg, hgx⟩ | h
  · exact Or.inr ⟨g, hg, hgx, fun R hR => hR g hg x, fun R hne hR => hne (hR g hg x)⟩
  · exact Or.inl h

end Carrier

/-- **Descent of the phase of a derived circle.** The representatives `A` and `A + A_*` are the
same return (primitive congruence: the translation by `A_*` is an automorphism of the complete
data), and the phase is a recorded scalar of the return: it takes equal values. -/
theorem descent_from_congruence {H : Type*} [Group H] [MulAction H ℝ] (S : Stage H) (χ : ℝ → ℂ)
    (hχ : InvariantFun S χ) (g : H) (hg : g ∈ S.Aut) (Astar : ℝ) (hgA : ∀ a : ℝ, g • a = a + Astar)
    (a : ℝ) : χ (a + Astar) = χ a := by
  rw [← hgA]; exact hχ g hg a

/-- **Cor. «Stage-stability», (ii), with the isometry derived.** If `R₁, R₂` are returns preserving
the recorded form `H` and `R₂⁻¹R₁ = λU` with `U` an `H`-isometry and `λ > 0`, then `λ = 1`. -/
theorem relative_unit_from_returns {W : Type*} [AddCommGroup W] [Module ℝ W]
    (H : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hH : ∃ v w, H v w ≠ 0) (R₁ R₂ : W ≃ₗ[ℝ] W)
    (h₁ : ∀ v w, H (R₁ v) (R₁ w) = H v w) (h₂ : ∀ v w, H (R₂ v) (R₂ w) = H v w)
    (U : W →ₗ[ℝ] W) (hU : ∀ v w, H (U v) (U w) = H v w) {lam : ℝ} (hlam : 0 < lam)
    (hT : ∀ v, R₂.symm (R₁ v) = lam • U v) : lam = 1 := by
  apply relative_unit H hH U hU hlam
  intro v w
  have hiso : ∀ v w, H (R₂.symm v) (R₂.symm w) = H v w := fun v w => by
    rw [← h₂ (R₂.symm v) (R₂.symm w)]; simp
  simp only [LinearMap.smul_apply, ← hT]
  rw [hiso, h₁]

/-- **A readout constructed from the comparison is invariant under its isometries.** The readout of
a family `u` is `Ψ G u` for a label-free construction `Ψ` (`Ψ(AᵀGA) u = Ψ G (A u)`); the
isometries of `G` are the automorphisms of the complete data. -/
theorem readout_invariant_from_construction {r : ℕ}
    (Ψ : Matrix (Fin n) (Fin n) ℝ → (Fin r → Fin n → ℝ) → ℝ)
    (hΨ : ∀ A G' u, Ψ (Aᵀ * G' * A) u = Ψ G' (fun i => A *ᵥ u i)) (G A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ * G * A = G) (u : Fin r → Fin n → ℝ) : Ψ G (fun i => A *ᵥ u i) = Ψ G u := by
  rw [← hΨ, hA]

/-- **The analytic symbol is even.** `−1` is an isometry of every comparison; a symbol constructed
from `G` by a label-free rule therefore satisfies `K(−k) = K(k)`. -/
theorem symbol_even_from_minus_one {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (Φ : LinearMap.BilinForm ℝ V → V → W)
    (hΦ : ∀ (g : V ≃ₗ[ℝ] V) (G' : LinearMap.BilinForm ℝ V) (k : V),
      Φ (G'.compl₁₂ (g : V →ₗ[ℝ] V) (g : V →ₗ[ℝ] V)) k = Φ G' (g k))
    (G : LinearMap.BilinForm ℝ V) (k : V) : Φ G (-k) = Φ G k := by
  have hiso : G.compl₁₂ ((LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)
      ((LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = G := by
    ext x y; simp
  have := constructed_symbol_natural Φ hΦ G (LinearEquiv.neg ℝ) hiso k
  simpa using this

/-- **Prop. «Canonical cotangent source pairing», (i).** A marked source enters the response
equation `𝓔_G + J_G = 0` as an inhomogeneous term added to the one-form `𝓔_G`; it therefore takes
values where `𝓔_G` does: it is the covector `−𝓔_G`, and its coupling has differential `⟨J, ·⟩`. -/
theorem source_is_covector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓔G : E →L[ℝ] ℝ) (J : E → ℝ) (heq : ∀ h, 𝓔G h + J h = 0) (G₀ G : E) :
    J = ⇑(-𝓔G) ∧ HasFDerivAt (fun G => (-𝓔G) (G - G₀)) (-𝓔G) G := by
  refine ⟨funext fun h => by simp; linarith [heq h], ?_⟩
  exact (-𝓔G).hasFDerivAt.comp G ((hasFDerivAt_id G).sub_const G₀)

/-- **Prop. «Canonical cotangent source pairing», (ii).** The source of a constructed sector is the
restriction of the one covector: composition with the constructed projector. -/
theorem sector_source {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] ℝ)
    (P : E →L[ℝ] E) (hP : P ∘L P = P) (h : E) : (J ∘L P) (P h) = J (P h) := by
  have := congrArg (fun L => L h) hP
  simp only [ContinuousLinearMap.comp_apply] at this ⊢
  rw [this]

section Joint

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-- **Theorem «Joint selection of signature, history direction and dimension», assembled.** The
return `R(s)` on the TT block of `d − 1` transverse directions, with generator `A`, natural under
`SO(d−1)` with a continuous sign character, preserving the TT block and whose orbits solve the
one-pole equation `ü = −ω² u`, forces `d − 1 = 2`, `D = 4`, for a nonzero block. -/
theorem joint_selection (hSO : Cited.SOConnected)
    (hnz : ∃ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h ∧ h.trace = 0 ∧ h ≠ 0)
    (R : ℝ → Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (hω : ω ≠ 0)
    (hR0 : R 0 = ContinuousLinearMap.id ℝ _)
    (hgen : ∀ s w, HasDerivAt (fun s => R s w) (R s (A w)) s)
    (hhist : ∀ w, ∃ v : ℝ → Matrix (Fin n) (Fin n) ℝ, ∀ s, HasDerivAt (fun s => R s w) (v s) s ∧
      HasDerivAt v (-((ω ^ 2) • R s w)) s)
    (hpres : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (A h)ᵀ = A h ∧ (A h).trace = 0)
    (χ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hχc : ContinuousOn χ (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (hχv : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, χ Q = 1 ∨ χ Q = -1) (hχ1 : χ 1 = 1)
    (hnat : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ,
      hᵀ = h → h.trace = 0 → A (Q * h * Qᵀ) = χ Q • (Q * A h * Qᵀ)) :
    n = 2 ∧ n + 2 = 4 := by
  have hsq : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (A : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) ((A : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) h) =
        -(ω ^ 2) • h := fun h _ _ => by
    have := square_of_history R A (ω ^ 2) hR0 hgen hhist h
    rw [neg_smul]
    exact this
  have hcomm := commutes_with_rotations hSO (A : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) χ hχc hχv hχ1
    (fun Q hQ h hs ht => hnat Q hQ h hs ht)
  exact tt_return_dimension hnz _ (fun h hs ht => hpres h hs ht) hcomm ω hω hsq

end Joint

end QEG.PaperI

namespace QEG.PaperI

/-- **Theorem «Primitive faithful character of a derived circle», composed**: the descent of the
phase is derived from primitive congruence (`descent_from_congruence`) instead of assumed. -/
theorem faithful_character_composed (hC : Cited.RealCharacters) {H : Type*} [Group H]
    [MulAction H ℝ] (S : Stage H) {Astar : ℝ} (hA : 0 < Astar) (χ : ℝ → ℂ) (hχc : Continuous χ)
    (hχm : ∀ a b, χ (a + b) = χ a * χ b) (hχu : ∀ a, ‖χ a‖ = 1) (hχ : InvariantFun S χ)
    (g : H) (hg : g ∈ S.Aut) (hgA : ∀ a : ℝ, g • a = a + Astar)
    (hfaith : ∀ a, χ a = 1 → ∃ m : ℤ, a = m * Astar) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ a, χ a = Complex.exp (2 * Real.pi * Complex.I * ((n * a / Astar : ℝ) : ℂ)) :=
  faithful_character hC hA χ hχc hχm hχu (descent_from_congruence S χ hχ g hg Astar hgA) hfaith


/-- **Theorem «Primitive faithful character», orientation.** The two faithful characters
`n = ±1` are exchanged by the orientation reversal `a ↦ −a` of the action line, which is unmarked
(clause (e)); in the orientation in which the return is read, the character has `n = 1`. -/
theorem faithful_character_oriented (hC : Cited.RealCharacters) {H : Type*} [Group H]
    [MulAction H ℝ] (S : Stage H) {Astar : ℝ} (hA : 0 < Astar) (χ : ℝ → ℂ) (hχc : Continuous χ)
    (hχm : ∀ a b, χ (a + b) = χ a * χ b) (hχu : ∀ a, ‖χ a‖ = 1) (hχ : InvariantFun S χ)
    (g : H) (hg : g ∈ S.Aut) (hgA : ∀ a : ℝ, g • a = a + Astar)
    (hfaith : ∀ a, χ a = 1 → ∃ m : ℤ, a = m * Astar) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ a, χ (σ * a) = Complex.exp (2 * Real.pi * Complex.I * ((a / Astar : ℝ) : ℂ)) := by
  obtain ⟨k, hk, hχk⟩ :=
    faithful_character_composed hC S hA χ hχc hχm hχu hχ g hg hgA hfaith
  rcases hk with rfl | rfl
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    rw [one_mul, hχk]; push_cast; ring_nf
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    rw [hχk]; push_cast; ring_nf
end QEG.PaperI

namespace QEG.PaperI

open Matrix

/-- **Odd terms of a constructed symbol vanish**: evenness is derived from naturality under the
isometry `−1` (`symbol_even_from_minus_one`). -/
theorem symbol_odd_zero_constructed {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Φ : LinearMap.BilinForm ℝ (Fin m → ℝ) → (Fin m → ℝ) → W)
    (hΦ : ∀ (g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (G' : LinearMap.BilinForm ℝ (Fin m → ℝ)) k,
      Φ (G'.compl₁₂ (g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) k =
        Φ G' (g k))
    (G : LinearMap.BilinForm ℝ (Fin m → ℝ)) (n : ℕ) (hodd : Odd n)
    (hhom : ∀ (t : ℝ) k, Φ G (t • k) = t ^ n • Φ G k) (k : Fin m → ℝ) :
    (2 : ℝ) • Φ G k = 0 :=
  symbol_odd_zero (Φ G) n hodd hhom (fun k => symbol_even_from_minus_one Φ hΦ G k) k

/-- **Primitive readouts factor through the Gram data, composed**: the invariance of a readout
constructed from the comparison is derived (`readout_invariant_from_construction`). -/
theorem readout_factors_constructed (hW : Cited.Witt) {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hGs : Gᵀ = G) (hG : G.det ≠ 0) (Ψ : Matrix (Fin n) (Fin n) ℝ → (Fin r → Fin n → ℝ) → ℝ)
    (hΨ : ∀ A G' u, Ψ (Aᵀ * G' * A) u = Ψ G' (fun i => A *ᵥ u i))
    (u w : Fin r → Fin n → ℝ) (hrel : ∀ c : Fin r → ℝ, ∑ i, c i • u i = 0 ↔ ∑ i, c i • w i = 0)
    (hgram : ∀ i j, u i ⬝ᵥ (G *ᵥ u j) = w i ⬝ᵥ (G *ᵥ w j)) : Ψ G u = Ψ G w :=
  readout_factors hW G hGs hG (Ψ G)
    (fun A hA u => readout_invariant_from_construction Ψ hΨ G A hA u) u w hrel hgram

end QEG.PaperI
