module

public import QEG.Unification.Chain.SourceQuantum
public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.PhaseOrigin

/-!
# Gravity and electromagnetism from the postulate of Paper I

`gravity_electromagnetism`: one world `W`, the postulate `W.SingleSubstrate` stated once for it, and the chain of Paper I in it (`OneChain`). Every clause is the conclusion of a module of
`QEG/Unification/Chain`, whose starting point is the conclusion of an earlier one:

`OnePostulate` (Paper I) → `JointDensity` → `GradeTwo`, `Invariants` → `JointForm` → `Selection` → `Signature` → `EinsteinMaxwell` → `FieldEquations` → `Einstein` → `Constants`;
`OnePostulate` → `ReturnCircle`, `PhaseOrigin`; `Signature` → `NullFrame` → `Radiative` → `SourceQuantum`.

**Premises besides the postulate.** They are the readings, of the same kind as those of `OneChain`: the joint response of the carrier (`JointCarrier`), whose metric sector is the response `R.D` of Paper I,
the phase frames, the admissibility of the comparisons, the carrier form and the representations, each a `Part` of `W`; the regularity of the response in the jets; and `PhaseRead`, that the response of the
carrier changes along some variation of the connection.
**Cited theorems**: those of the chain of Paper I and `Cited.WeylRankFour`, the first fundamental theorem of Weyl for tensors of rank four.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix Module QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

variable {n : ℕ} {W : World} {hW : W.SingleSubstrate} {hODE : PaperI.Cited.ConstantCoefficientDimension} {hCN : PaperI.Cited.CurvatureNatural}
  {hGF : PaperI.Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : RawCarrier W n}

/-- the carrier of the chain, with its history -/
noncomputable def historyOf (C : OneChain W hW hODE inertia_open hCN hGF hCF K) (hH : PaperI.Cited.HoelderLine)
    (hO : PaperI.Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) : HistoryRealization hODE (K.carrier hW).model n :=
  (C.toChain hH C.exists_ξ₀.choose C.exists_ξ₀.choose_spec.1 C.exists_ξ₀.choose_spec.2).toReturn.toHistory hH hO

/-- the carrier of the chain, with its transverse block at a covector `ξ₀` orthogonal to the history and non-characteristic -/
noncomputable def jointOf (C : OneChain W hW hODE inertia_open hCN hGF hCF K) (hH : PaperI.Cited.HoelderLine)
    (hO : PaperI.Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hOT : PaperI.Cited.FiniteDimOneParameter (ttS n)) (hSF : PaperI.Cited.SchurFrobenius)
    (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (ξ₀ : Idx n → ℝ) (h₁ : C.prim.Gb C.ds ξ₀ = 0) (h₂ : C.prim.Gb ξ₀ ξ₀ ≠ 0) : JointRealization hODE (K.carrier hW).model n :=
  ((C.toChain hH ξ₀ h₁ h₂).toReturnJoint hH hO hSF hFFT hU).toJoint hH hO hOT

/-- **The phase is read**: on the flat comparison the response of the carrier changes at first order along some variation of the connection. -/
def PhaseRead {𝒲 : World} {M : CarrierModel} {R : FlatRealization M n} {e : Idx n ≃ Fin 4} (J : JointCarrier 𝒲 R e) : Prop :=
  ∃ a φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) ∧ (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) ∧ (∀ ν, HasCompactSupport (φ ν)) ∧
    deriv (phaseVar J.𝓛 (fun _ => flatG R e) (fun _ _ => 0) a φ) 0 ≠ 0

/-- **The descent of the phase** (Lemma 4.1 (ii), (iii), Proposition 4.2), for the readings that are parts of `W`. -/
theorem phase_descent (hW : W.SingleSubstrate) :
    -- no quantity of the world distinguishes two phase origins, and none is recorded
    (∀ (G O κ : Type) [AddGroup G] [Nontrivial G] [AddTorsor G O] (q : κ → O → ℝ), (originWorld W.B G q).Part W →
      (∀ k o o', q k o = q k o') ∧ ∀ k o, ¬ ∀ o', q k o' = q k o → o' = o) ∧
    -- the phase bundle is a product
    (∀ (ι B : Type) [TopologicalSpace B] (O Fr : B → Type) [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)] [∀ x, MulAction Lorentz.LorH (Fr x)]
      [∀ x, MulAction Lorentz.LorH (O x)], (∀ x (e e' : Fr x), ∃ Λ : Lorentz.LorH, Λ • e = e') →
      (∀ x (Λ : Lorentz.LorH) (t : AddCircle (2 * Real.pi)) (o : O x), Λ • (t +ᵥ o) = t +ᵥ Λ • o) →
      ∀ φ : ∀ x, Fr x → O x, (∀ x, (frameWorld W.B (φ x)).Part W) →
      ∀ (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O) (E : ι → ∀ x, Fr x), (∀ i x, F.σ i x = φ x (E i x)) →
        (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧ Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace)) ∧
    -- every connection is admissible off shell
    (∀ A : X → Set X, (admWorld W.B A).Part W → ∀ a₀ : Fin 4 → X → ℝ, (∀ x, (fun l => a₀ l x) ∈ A x) → ∀ (a : Fin 4 → X → ℝ) x, (fun l => a l x) ∈ A x) :=
  ⟨fun _ _ _ _ _ _ _ P => ⟨fun k o o' => origin_unread (P.single hW) k o o', fun k o => no_origin_recorded (P.single hW) k o⟩,
    fun _ _ _ _ _ _ _ _ h1 h2 _ P F E h3 => bundle_trivial h1 h2 (fun x => (P x).single hW) F E h3,
    fun _ P _ h0 a x => every_connection (P.single hW) h0 a x⟩

/-- **Gravity and electromagnetism from one postulate.** -/
theorem gravity_electromagnetism (C : OneChain W hW hODE inertia_open hCN hGF hCF K) (hH : PaperI.Cited.HoelderLine)
    (hO : PaperI.Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hOT : PaperI.Cited.FiniteDimOneParameter (ttS n)) (hSF : PaperI.Cited.SchurFrobenius)
    (hSO : PaperI.Cited.SOConnected) (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (hWeyl : Cited.WeylRankFour) :
    -- 1. the dimension, and the return of the strain polarization is a circle (Lemma 4.1 (i))
    n + 2 = 4 ∧
    (∀ (ξ₀ : Idx n → ℝ) (h₁ : C.prim.Gb C.ds ξ₀ = 0) (h₂ : C.prim.Gb ξ₀ ξ₀ ≠ 0), ∃ hn : n = 2, ∃ β : ℝ, β ≠ 0 ∧ β ^ 2 = -(C.prim.Gb ξ₀ ξ₀ / C.prim.Gb C.ds C.ds) ∧
      ∀ (t : ℝ) (s : sym0), (jointOf C hH hO hOT hSF hFFT hU ξ₀ h₁ h₂).tt.Rr t (toBlock hn s) = toBlock hn (circ2 (β * t) s)) ∧
    -- 2. for every numbering of the coordinates and every joint response of the carrier that reads the phase
    ∀ (e : Idx n ≃ Fin 4) (J : JointCarrier W C.prim.toFlatRealization e), PhaseRead J →
    ∃ s c z θ : ℝ, (s = 1 ∨ s = -1) ∧ c ≠ 0 ∧ z ≠ 0 ∧ OnSheet s (flatG C.prim.toFlatRealization e) ∧
    -- 3. the comparison and the phase are read in one functional, and it is `c R + z f²` (Theorem 5.1)
    J.dens J.bG = J.𝓛 ∧ Selected J.𝓛 s c z θ ∧
    (∀ G a, SheetField s G → jointAction J.𝓛 G a = ∫ x, ((c * QEG.Connection.scalar G x + z * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x)) ∧
    -- 4. in the constants `G_N`, `α`
    (∀ cl ħ : ℝ, cl ≠ 0 → ħ ≠ 0 → newtonG s c cl ≠ 0 ∧ alphaPh z ħ ≠ 0 ∧ -4 * z = ħ / (4 * Real.pi * alphaPh z ħ) ∧
      ħ / (16 * Real.pi * alphaPh z ħ) / (cl ^ 3 / (16 * Real.pi * newtonG s c cl)) = ħ * newtonG s c cl / (alphaPh z ħ * cl ^ 3) ∧
      ∀ G, SheetField s G → ∀ a x, J.𝓛 (jpt J.N G a x) * Real.sqrt |(G x).det| =
        (cl ^ 3 / (16 * Real.pi * newtonG s c cl) * scalarP s G x - ħ / (16 * Real.pi * alphaPh z ħ) * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x) ∧
    -- 5. the Einstein equations, nonlinear, with the phase stress as source
    (∀ cl : ℝ, cl ≠ 0 → ∀ G, SheetField s G → ∀ a : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) →
      ((∀ δ : X → M4, (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun x => δ x i j) → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ → deriv (totalVar J.𝓛 G δ a) 0 = 0) ↔
        ∀ x i j, einU G x i j = 8 * Real.pi * newtonG s c cl / cl ^ 4 * stressU s cl (-4 * z) (G x) (fMat a x) i j)) ∧
    -- 6. Maxwell's equations with a current, its conservation, and the Lorentz force (Theorem 6.1 (ii), (iii))
    (∀ G, SheetField s G → ∀ j a : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) → (∀ ν, Continuous (j ν)) →
      ((∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar J.𝓛 G j a φ) 0 = 0) ↔
        ∀ ν x, ∑ μ, dd (fdens (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G) a μ ν) μ x = j ν x) ∧
      ((∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar J.𝓛 G j a φ) 0 = 0) →
        ((∀ ν, ContDiff ℝ 3 (a ν)) → ∀ x, ∑ ν, dd (j ν) ν x = 0) ∧
        ∀ x ν, -4 * z * (∑ μ, dd (Td G a μ ν) μ x - ∑ μ, ∑ l, chris (invMet G x) (dgAt G x) l μ ν * Td G a μ l x) = ∑ ρ, j ρ x * curv a ν ρ x)) ∧
    -- 7. the radiative content at every null momentum, `2 + 2`, and the split of the carrier form (Theorems 4.3 and 6.1 (iv))
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = C.prim.K ∧
      ∀ k : Fin 4 → ℝ, k ≠ 0 → k2 (flatG C.prim.toFlatRealization e)⁻¹ k = 0 →
        ∃ (V : Submodule ℝ (Conf (Fin 4))) (T : V →ₗ[ℝ] sym0 × (Fin 2 → ℝ)) (L : ℝ → M4) (hL : ∀ θ, ∀ x ∈ V, act (L θ) x ∈ V),
          (∀ x, x ∈ V ↔ ∀ y : Conf (Fin 4), polar (carrierSym C.prim.toFlatRealization e cd z k) x y = 0) ∧
          Function.Surjective T ∧ (∀ x : V, T x = 0 ↔ x.1 ∈ Origins k) ∧ finrank ℝ (V ⧸ (Origins k).submoduleOf V) = 4 ∧
          (∀ (θ : ℝ) (x : V), T ⟨act (L θ) x.1, hL θ x.1 x.2⟩ = (rotS θ (T x).1, rotV θ (T x).2)) ∧
          ∀ F : CarrierForm W (flatG C.prim.toFlatRealization e)⁻¹ k, ∀ x₂ x₁ y₂ y₁ : V, (T x₂).2 = 0 → (T x₁).1 = 0 → (T y₂).2 = 0 → (T y₁).1 = 0 →
            F.ω (x₂.1 + x₁.1) (y₂.1 + y₁.1) = F.ω x₂.1 y₂.1 + F.ω x₁.1 y₁.1 := by
  obtain ⟨hn, -⟩ := return_circle (jointOf C hH hO hOT hSF hFFT hU _ C.exists_ξ₀.choose_spec.1 C.exists_ξ₀.choose_spec.2) hSF hSO hFFT hU
  refine ⟨by rw [hn], fun ξ₀ h₁ h₂ => return_circle (jointOf C hH hO hOT hSF hFFT hU ξ₀ h₁ h₂) hSF hSO hFFT hU, fun e J hread => ?_⟩
  obtain ⟨s, hs, hflat, c, z, θ, hc, hall⟩ := einstein_maxwell hW (historyOf C hH hO) e J hSF hFFT hU hWeyl
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hsel : Selected J.𝓛 s c z θ := fun G a hG => (hall G a hG).1
  obtain ⟨a, φ, h1, h2, h3, h4⟩ := hread
  have hz : z ≠ 0 := phase_read hsel hs2 (G := fun _ => flatG C.prim.toFlatRealization e) ⟨fun _ _ => contDiff_const, fun _ => hflat⟩ h1 h2 h3 h4
  obtain ⟨cd, hcd, hrad⟩ := radiative_content (historyOf C hH hO) e hSF hFFT hU hz
  refine ⟨s, c, z, θ, hs, hc, hz, hflat, J.one_functional hW, hsel, fun G a hG => (hall G a hG).2, fun cl ħ hcl hħ => ?_, fun cl hcl G hG a ha => einstein_constants hsel hs2 hc hcl hG ha,
    fun G hG j a ha hj => ⟨maxwell_iff hsel hs2 hG ha hj, fun hst => ⟨fun ha3 x => current_conserved hsel hs2 hG ha3 hj hst x, fun x ν => lorentz_force hsel hs2 hG ha hj hst x ν⟩⟩,
    cd, hcd, fun k hk hk0 => ?_⟩
  · exact ⟨(newton_coeff hs2 hc hcl).1, (alpha_coeff hz hħ).1, stiffness hz hħ, ratio hs2 hc hz hcl hħ, fun G hG a x => joint_action_constants hsel hs2 hc hz hcl hħ hG a x⟩
  · obtain ⟨V, T, L, hL, r1, r2, r3, r4, r5, r6⟩ := hrad k hk hk0
    exact ⟨V, T, L, hL, r1, r2, r3, r4, r6, fun F => (form_split hW F hL r3 r5 r6).2⟩

end QEG.Unification.Chain
