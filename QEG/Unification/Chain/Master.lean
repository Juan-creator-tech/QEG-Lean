module

public import QEG.Unification.Chain.SourceQuantum
public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.StaticConstants
public import QEG.Unification.Chain.StaticReadings
public import QEG.Unification.Chain.NewtonIdentification
public import QEG.Unification.Chain.MetricHandoff
public import QEG.Unification.Chain.PhaseOrigin

/-!
# Gravity and electromagnetism from the postulate of Paper I

`gravity_electromagnetism`: one world `W`, the postulate `W.SingleSubstrate` stated once for it, and the chain of Paper I in it (`OneChain`). Every clause is the conclusion of a module of
`QEG/Unification/Chain`, whose starting point is the conclusion of an earlier one:

`OnePostulate` (Paper I) → `JointDensity` → `GradeTwo`, `Invariants`, `WeylFour` → `JointForm` → `Selection` (with `Order`) → `Signature` → `EinsteinMaxwell` → `FieldEquations` → `Einstein` → `Constants`;
`Selection` → `SymbolLine` → `Modulus` → `Calibration`; `OnePostulate` → `ReturnCircle`, `PhaseOrigin`; `Signature` → `NullFrame` → `Radiative` → `CarrierFlux` → `SourceQuantum`;
`OnePostulate` → `PhaseSeed` → `PhaseHistory` → `PhaseFast` → `StaticConstants` (the phase line; it is read in the static fields of the joint action, `em_identification`) → `MetricHandoff`.

**Premises besides the postulate.** They are the readings, of the same kind as those of `OneChain`, each a `Part` of `W`: the joint response of the carrier (`JointCarrier`), a finite-order germ whose metric
sector is by definition the response `R.D` of Paper I; the two static blocks (`StaticPorts`); in `phase_descent` and `alpha_quantum`, the phase frames, the admissibility of the comparisons and the representations; the phase line
(`PhaseCarrier`), read in the static fields of the joint action (`ActionLine`), and the homogeneous cell (`StaticCell`). The reading of the phase (`z ≠ 0`) and the common sign of `G_N` and `α` are conclusions;
the orientation `u` makes that sign positive. That the response is determined by its orders is a reading (`JointCarrier.order`); with the character `t²` it is equivalent to its being twice differentiable at the vacuum.
**Cited theorems**: those of the chain of Paper I. Weyl's theorem for tensors of rank four is proved (`WeylFour`).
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

/-- **The response in the orientation `u = ±1`**: the action, its momenta and `ħ` reversed together. -/
def oriented {N : ℕ} (u : ℝ) (𝓛 : JPt N → ℝ) : JPt N → ℝ := fun p => u * 𝓛 p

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

/-- **One coupling** (Theorem 6.1 (i)): along `G + ε κ_g h` the phase sector and any finite family of further functionals `S i` of the same metric, with Hilbert sources `T i`, enter with the same coefficient `κ_g`, and the
total source is the sum. -/
def OneCoupling {N : ℕ} (𝓛 : JPt N → ℝ) (s z : ℝ) : Prop :=
  ∀ G h : X → M4, SheetField s G → ∀ a : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) → (∀ i j, ContDiff ℝ 2 fun x => h x i j) → (∀ x, (h x)ᵀ = h x) → HasCompactSupport h → ∀ (κg : ℝ) (κ : Type) (I : Finset κ)
    (S : κ → (X → M4) → ℝ) (T : κ → X → Fin 4 × Fin 4 → ℝ), (∀ i ∈ I, ∀ b, Continuous fun x => T i x b) →
    (∀ i ∈ I, ∀ δ : X → M4, (∀ i j, ContDiff ℝ 2 fun x => δ x i j) → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ → HasDerivAt (fun ε : ℝ => S i fun x => G x + ε • δ x) (∫ x, ∑ b, δ x b.1 b.2 * T i x b) 0) →
    HasDerivAt (fun ε : ℝ => metricVar 𝓛 G (fun x => κg • h x) a ε + ∑ i ∈ I, S i fun x => G x + ε • (κg • h x))
      (κg * ∫ x, ∑ b : Fin 4 × Fin 4, h x b.1 b.2 * (phaseSource (-4 * z) (G x) (fMat a x) b + ∑ i ∈ I, T i x b)) 0

/-- **Gravity and electromagnetism from one postulate.** -/
theorem gravity_electromagnetism (C : OneChain W hW hODE inertia_open hCN hGF hCF K) (hH : PaperI.Cited.HoelderLine)
    (hO : PaperI.Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hOT : PaperI.Cited.FiniteDimOneParameter (ttS n)) (hSF : PaperI.Cited.SchurFrobenius)
    (hSO : PaperI.Cited.SOConnected) (hFFT : PaperI.Cited.FFTOrthogonalSymbols) (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    -- 1. the dimension, and the return of the strain polarization is a circle (Lemma 4.1 (i))
    n + 2 = 4 ∧
    (∀ (ξ₀ : Idx n → ℝ) (h₁ : C.prim.Gb C.ds ξ₀ = 0) (h₂ : C.prim.Gb ξ₀ ξ₀ ≠ 0), ∃ hn : n = 2, ∃ β : ℝ, β ≠ 0 ∧ β ^ 2 = -(C.prim.Gb ξ₀ ξ₀ / C.prim.Gb C.ds C.ds) ∧
      ∀ (t : ℝ) (s : sym0), (jointOf C hH hO hOT hSF hFFT hU ξ₀ h₁ h₂).tt.Rr t (toBlock hn s) = toBlock hn (circ2 (β * t) s)) ∧
    -- the circle of the return is `ℝ/2πℤ`, faithfully; the rotation by `θ` about the ray is its element `2θ`; and the return on the block is the one on the ray `e₃`
    ((∀ s, returnOp 0 s = s) ∧ (∀ x y s, returnOp (x + y) s = returnOp x (returnOp y s)) ∧ Function.Injective returnOp) ∧ (∀ (θ : ℝ) (s : sym0), rotS θ s = circ2 (2 * θ) s) ∧
    (∀ (θ : ℝ) (s : sym0), RayCircle.circleOp RayCircle.e₃ θ (RayCircle.embT s) = RayCircle.embT (circ2 θ s)) ∧
    -- no equivariant linear map joins the polarizations of the strain and of the phase (Theorem 4.3)
    ((∀ L : sym0 →ₗ[ℝ] (Fin 2 → ℝ), (∀ θ s, L (rotS θ s) = rotV θ (L s)) → L = 0) ∧ ∀ L : (Fin 2 → ℝ) →ₗ[ℝ] sym0, (∀ θ v, L (rotV θ v) = rotS θ (L v)) → L = 0) ∧
    -- 2. for every numbering of the coordinates, every joint response of the carrier and its two static blocks; `u` is the orientation of the action
    (∀ (e : Idx n ≃ Fin 4) (J : JointCarrier W C.prim.toFlatRealization e) (P : StaticPorts W C.prim e J.𝓛 C.ds),
    ∃ s u c z θ : ℝ, (s = 1 ∨ s = -1) ∧ (u = 1 ∨ u = -1) ∧ c ≠ 0 ∧ z ≠ 0 ∧ OnSheet s (flatG C.prim.toFlatRealization e) ∧
    -- 3. the comparison and the phase are read in one functional, and it is `c R + z f²` (Theorem 5.1)
    J.dens J.bG = J.𝓛 ∧ Selected (oriented u J.𝓛) s c z θ ∧
    (∀ G a, SheetField s G → jointAction (oriented u J.𝓛) G a = ∫ x, ((c * QEG.Connection.scalar G x + z * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x)) ∧
    -- no second variation mixes the metric and the phase: the phase enters by its square; and the source has one coupling
    (∀ G a, SheetField s G → (∀ ν, ContDiff ℝ 2 (a ν)) → ∀ (r : ℝ) x, oriented u J.𝓛 (jpt J.N G (r • a) x) * Real.sqrt |(G x).det| =
      c * QEG.Connection.scalar G x * Real.sqrt |(G x).det| + r ^ 2 * (z * fSq G a x * Real.sqrt |(G x).det| + θ * fDual a x)) ∧ OneCoupling (oriented u J.𝓛) s z ∧
    -- 4. in the constants `G_N > 0`, `α > 0`; the square of the unit of the phase is `8ħG_N/(αc³)`; the static product `(3/5) D` in the units of the action is the choice of the unit of length `L`, `L² = (5/24) α² ℓ²/D`
    (∀ cl ħ : ℝ, 0 < cl → 0 < ħ → 0 < newtonG s c cl ∧ 0 < alphaPh z ħ ∧ -4 * z = ħ / (4 * Real.pi * alphaPh z ħ) ∧
      P.ell ^ 2 = 8 * ħ * newtonG s c cl / (alphaPh z ħ * cl ^ 3) ∧
      (∀ L D : ℝ, 0 < L → 0 < D → (newtonG s c cl / cl ^ 4 * (alphaPh z ħ * ħ * cl) / L ^ 2 = 3 / 5 * D ↔ L ^ 2 = 5 / 24 * alphaPh z ħ ^ 2 * P.ell ^ 2 / D)) ∧
      ħ / (16 * Real.pi * alphaPh z ħ) / (cl ^ 3 / (16 * Real.pi * newtonG s c cl)) = ħ * newtonG s c cl / (alphaPh z ħ * cl ^ 3) ∧
      ∀ G, SheetField s G → ∀ a x, oriented u J.𝓛 (jpt J.N G a x) * Real.sqrt |(G x).det| =
        (cl ^ 3 / (16 * Real.pi * newtonG s c cl) * scalarP s G x - ħ / (16 * Real.pi * alphaPh z ħ) * fSq G a x) * Real.sqrt |(G x).det| + θ * fDual a x) ∧
    -- 5. the Einstein equations, nonlinear, with the phase stress as source
    (∀ cl : ℝ, 0 < cl → ∀ G, SheetField s G → ∀ a : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) →
      ((∀ δ : X → M4, (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun x => δ x i j) → (∀ x, (δ x)ᵀ = δ x) → HasCompactSupport δ → deriv (totalVar (oriented u J.𝓛) G δ a) 0 = 0) ↔
        ∀ x i j, einU G x i j = 8 * Real.pi * newtonG s c cl / cl ^ 4 * stressU s cl (-4 * z) (G x) (fMat a x) i j)) ∧
    -- 6. Maxwell's equations with a current, its conservation, and the Lorentz force (Theorem 6.1 (ii), (iii))
    (∀ G, SheetField s G → ∀ j a : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) → (∀ ν, Continuous (j ν)) →
      ((∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar (oriented u J.𝓛) G j a φ) 0 = 0) ↔
        ∀ ν x, ∑ μ, dd (fdens (fun y => -4 * z * Real.sqrt |(G y).det|) (invF G) a μ ν) μ x = j ν x) ∧
      ((∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar (oriented u J.𝓛) G j a φ) 0 = 0) →
        ((∀ ν, ContDiff ℝ 3 (a ν)) → ∀ x, ∑ ν, dd (j ν) ν x = 0) ∧
        ∀ x ν, -4 * z * (∑ μ, dd (Td G a μ ν) μ x - ∑ μ, ∑ l, chris (invMet G x) (dgAt G x) l μ ν * Td G a μ l x) = ∑ ρ, j ρ x * curv a ν ρ x)) ∧
    -- 7. the radiative content at every null momentum, `2 + 2`, and the form of the carrier (Theorems 4.3 and 6.1 (iv))
    -- (`carrierSym` is the quadratic density of the joint action before the orientation on the wave `x sin(k·X)`; `u * c`, `u * z` are its coefficients)
    (∀ k a : Fin 4 → ℝ, waveDens J.𝓛 (flatG C.prim.toFlatRealization e) k a = phSym (u * z) (flatG C.prim.toFlatRealization e)⁻¹ k a * Real.sqrt |(flatG C.prim.toFlatRealization e).det|) ∧
    (∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = C.prim.K ∧
      ∀ k : Fin 4 → ℝ, k ≠ 0 → k2 (flatG C.prim.toFlatRealization e)⁻¹ k = 0 →
        ∃ (V : Submodule ℝ (Conf (Fin 4))) (T : V →ₗ[ℝ] sym0 × (Fin 2 → ℝ)) (L : ℝ → M4) (hL : ∀ θ, ∀ x ∈ V, act (L θ) x ∈ V),
          (∀ x, x ∈ V ↔ ∀ y : Conf (Fin 4), polar (carrierSym C.prim.toFlatRealization e cd (u * z) k) x y = 0) ∧
          Function.Surjective T ∧ (∀ x : V, T x = 0 ↔ x.1 ∈ Origins k) ∧ finrank ℝ (V ⧸ (Origins k).submoduleOf V) = 4 ∧
          (∀ (θ : ℝ) (x : V), T ⟨act (L θ) x.1, hL θ x.1 x.2⟩ = (rotS θ (T x).1, rotV θ (T x).2)) ∧
          -- the form of the carrier through the conormal `m`, from the joint action: one coefficient, that of the curvature, and one comparison of the strain and of the phase in its unit `ℓ` (`carrier_form_properties` lists what follows)
          ∀ (m : Fin 4 → ℝ) (x y : V), fluxOf (carrierSym C.prim.toFlatRealization e cd (u * z)) k m x.1 y.1 =
            -(√|(flatG C.prim.toFlatRealization e).det| * (k ⬝ᵥ (flatG C.prim.toFlatRealization e)⁻¹ *ᵥ m)) * (u * c * radForm 1 (P.ell ^ 2) (T x) (T y))) ∧
    -- 8. the static field of the joint action for a charge `q` is `q/(4πZ) · 1/r`, `Z = −4z`; and the value of `α` (Section 7), for the source `ħ`, from the reading of the phase line in the static fields of the action
    (∀ (Ψ σ : ℝ → ℝ) (q r₀ : ℝ), ContDiff ℝ 2 Ψ → Continuous σ → 0 < r₀ → (∀ r, r₀ ≤ r → σ (r ^ 2) = 0) → ∫ r in (0 : ℝ)..r₀, 4 * Real.pi * r ^ 2 * σ (r ^ 2) = 1 → Filter.Tendsto Ψ Filter.atTop (nhds 0) →
      (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) → deriv (phaseVar (oriented u J.𝓛) (fun _ => s • eta) (staticJ q σ) (staticA Ψ) φ) 0 = 0) →
      ∀ r, r₀ ≤ r → Ψ (r ^ 2) = q / (4 * Real.pi * (-4 * z)) / r) ∧
    ∀ (A : PhaseCarrier W) (ħ : ℝ), Nonempty (ActionLine W A (oriented u J.𝓛) s ħ) →
      1 / alphaPh z ħ = 1 / A.z - 1 + 2 * A.z / (1 + A.z * (1 + 86 / 9 * bubbleR (4 * Real.pi ^ 2 * (1 - Real.exp (-A.z))))) ∧ A.z = 1 / (16 * Real.pi) * √(5 / (12 * Real.pi)) ∧
        137.035998 ≤ 1 / alphaPh z ħ ∧ 1 / alphaPh z ħ ≤ 137.036) ∧
    -- 9. the two static constants (Section 7): one modulus, and `𝒢 K_e = 3/5`
    -- the shear reading on the unit phase strain of an odd link, the volume reading on the unit energy field `I/3`
    (∀ S : StaticCell W, ∃ κ : ℝ, 0 < κ ∧ (∀ E, S.energy E = κ * comparison E) ∧ 9 / κ * (κ / 15) = 3 / 5 ∧
      (∀ (I : Incidence W) (i : Fin 3) (D : PhaseDisplacement I i) (e₁ e₂ : Fin 3 → ℝ) (φ : ℝ → ℝ), e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 →
        e₁ ⬝ᵥ e₂ = 0 → trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 → Continuous φ → φ 0 = 0 →
        (∀ θ s, circ2 θ s = rotS (φ θ) s) → (1 / 2 : ℝ) • (D.X - D.Xᵀ) = φ 1 • planeJ e₁ e₂ →
        ((1 / 2 : ℝ) • (D.X + D.Xᵀ))ᵀ = (1 / 2 : ℝ) • (D.X + D.Xᵀ) ∧ trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ)) = 0 ∧
          trace ((1 / 2 : ℝ) • (D.X + D.Xᵀ) * ((1 / 2 : ℝ) • (D.X + D.Xᵀ))) = 1 / 2) ∧
      (((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = (1 / 3 : ℝ) • 1 ∧
        traceFree ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ∧ trace ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1) ∧
      ∀ (Ssh Svol : Matrix (Fin 3) (Fin 3) ℝ), (Sshᵀ = Ssh ∧ trace Ssh = 0 ∧ trace (Ssh * Ssh) = 1 / 2) → (Svolᵀ = Svol ∧ traceFree Svol = 0 ∧ trace Svol = 1) →
        ∀ Ke KE : ℝ, (∀ q : ℝ, S.energy (q • Ssh) = Ke * q ^ 2) → (∀ q : ℝ, S.energy (q • Svol) = KE * q ^ 2) →
          ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ), (Bᵀ * B).PosDef →
            (∀ J : n → ℝ, IsLeast (Set.range fun u : n → ℝ => KE / 2 * (u ⬝ᵥ (Bᵀ * B) *ᵥ u) - J ⬝ᵥ u) (forceMin (Bᵀ * B) KE J)) ∧
            (∀ J : n → ℝ, IsLeast ((fun D : m → ℝ => Ke / 2 * (D ⬝ᵥ D)) '' {D | Bᵀ *ᵥ D = J}) (fluxMin (Bᵀ * B) Ke J)) ∧
            ∀ 𝒢 Kc : ℝ, StaticLaws B KE Ke 𝒢 Kc ↔ 𝒢 = 9 / κ ∧ Kc = κ / 15) ∧
    -- 10. the metric contact (Section 7): the two quadratic forms after the handoff, their quotient `𝒟_G`, and the static laws with it, `𝒢 K_e = (3/5) 𝒟_G`
    --     (the returned datum of each direction is a `DatumEnergy`, its energy derived; the direct TT term is the comparison of its record family, `ReturnRecord.gram`)
    ∀ (A : PhaseCarrier W) (S : StaticCell W) (Dt : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, DatumEnergy n),
      (∀ (n : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), n ⬝ᵥ n = 1 → Eᵀ = E → E *ᵥ n = 0 → trace E = 0 → ∀ F : ReturnRecord W n,
        IsLeast (Set.range fun q : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) => handoffE S Dt A.returned (F.gram A.returned E) E q) (rhoTT A.returned * trace (E * E) / 2)) ∧
      (∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → PaperIII.ttProj n 1 = 0) ∧
      (∀ E : Matrix (Fin 3) (Fin 3) ℝ, Eᵀ = E → traceFree E = 0 →
        IsLeast (Set.range fun q : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) => handoffE S Dt A.returned (trace (E * E)) E q) (rhoSc A.returned * trace (E * E) / 2)) ∧
      |contactG A.returned - (1 - 21 / 5 * A.returned ^ 2)| ≤ 17 * A.returned ^ 4 ∧ 0.999776 ≤ contactG A.returned ∧ contactG A.returned ≤ 0.999777 ∧
      ∃ κ : ℝ, 0 < κ ∧ (∀ E, S.energy E = κ * comparison E) ∧ contactG A.returned * (9 / κ) * (κ / 15) = 3 / 5 * contactG A.returned ∧
        ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (B : Matrix m n ℝ), (Bᵀ * B).PosDef → ∀ 𝒢 Kc : ℝ,
          StaticLaws B (rhoTT A.returned * (κ / 9) / rhoSc A.returned) (κ / 15) 𝒢 Kc ↔ 𝒢 = contactG A.returned * (9 / κ) ∧ Kc = κ / 15 := by
  obtain ⟨hn, -⟩ := return_circle (jointOf C hH hO hOT hSF hFFT hU _ C.exists_ξ₀.choose_spec.1 C.exists_ξ₀.choose_spec.2) hSF hSO hFFT hU
  refine ⟨by rw [hn], fun ξ₀ h₁ h₂ => return_circle (jointOf C hH hO hOT hSF hFFT hU ξ₀ h₁ h₂) hSF hSO hFFT hU, returnOp_circle, rotation_double, return_on_ray, readings_independent, fun e J P => ?_, fun S => static_clause hW S, fun A S Dt => metric_contact hW A S Dt⟩
  obtain ⟨s, hs, hflat, c, z, θ, hc, hall⟩ := einstein_maxwell hW (historyOf C hH hO) e J hSF hFFT hU
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hsel₀ : Selected J.𝓛 s c z θ := fun G a hG => (hall G a hG).1
  obtain ⟨hz₀, u, hu, hpos⟩ := constants_positive hW (historyOf C hH hO) e J hSF hFFT hU hs hflat hsel₀ hc P
  have hu2 : u * u = 1 := by rcases hu with h | h <;> rw [h] <;> norm_num
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu2
  have hsel : Selected (oriented u J.𝓛) s (u * c) (u * z) (u * θ) := (alpha_unit (ħ := 1) hsel₀ hu0).1
  have hc' : u * c ≠ 0 := mul_ne_zero hu0 hc
  have hz' : u * z ≠ 0 := mul_ne_zero hu0 hz₀
  obtain ⟨cd, hcd, hrad⟩ := carrier_form hW (historyOf C hH hO) e J hFFT hU hs2 hflat hsel₀ hc hz₀
  have hell : -s * c * P.ell ^ 2 = 2 * (-4 * z) := by
    obtain ⟨κ, -, h1, h2, -⟩ := calibration hW (historyOf C hH hO) e J hSF hFFT hU hs hflat hsel₀ hc P
    have hD : 0 < Real.sqrt |(historyOf C hH hO).G.det| := Real.sqrt_pos.2 (abs_pos.2 (historyOf C hH hO).G_unit.ne_zero)
    have hA : (2 * Real.pi ^ 2 * Real.sqrt |(historyOf C hH hO).G.det|) ≠ 0 := by have := Real.pi_pos; positivity
    refine mul_left_cancel₀ hA ?_
    rw [← h1] at h2; linear_combination -h2
  refine ⟨s, u, u * c, u * z, u * θ, hs, hu, hc', hz', hflat, J.one_functional hW, hsel, fun G a hG => ?_, fun G a hG ha r x => ?_,
    fun G h hG a ha hh hhs hhc κg κ I S T hT hvar => one_coupling hsel hs2 hG ha hh hhs hhc κg I S T hT hvar, fun cl ħ hcl hħ => ?_,
    fun cl hcl G hG a ha => einstein_constants hsel hs2 hc' hcl.ne' hG ha,
    fun G hG j a ha hj => ⟨maxwell_iff hsel hs2 hG ha hj, fun hst => ⟨fun ha3 x => current_conserved hsel hs2 hG ha3 hj hst x, fun x ν => lorentz_force hsel hs2 hG ha hj hst x ν⟩⟩,
    fun k a => ?_, ⟨cd, hcd, fun k hk hk0 => ?_⟩, fun Ψ σ q r₀ k1 k2 k3 k4 k5 k6 k7 => static_response hsel hs2 hz' k1 k2 q k3 k4 k5 k6 k7, fun A ħ ⟨hA⟩ => alpha_value hW A hsel hs2 hz' hA⟩
  · unfold jointAction
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hsel G a hG x)
  · rw [hsel G (r • a) hG x, ← phase_quadratic G a (fun ν => (ha ν).differentiable (by norm_num))]; ring
  · obtain ⟨p1, p2, p3⟩ := hpos cl ħ hcl hħ
    exact ⟨p1, p2, stiffness hz' hħ.ne', p3, fun L D hL hD => reference_length p1 p2 hħ hcl hL hD p3, ratio hs2 hc' hz' hcl.ne' hħ.ne', fun G hG a x => joint_action_constants hsel hs2 hc' hz' hcl.ne' hħ.ne' hG a x⟩
  · rw [show u * (u * z) = z by rw [← mul_assoc, hu2, one_mul]]; exact waveDens_eq hsel₀ hflat k a
  · obtain ⟨V, T, L, hL, r1, r2, r3, r4, -, r6, r7⟩ := hrad k hk hk0
    rw [show u * (u * z) = z by rw [← mul_assoc, hu2, one_mul], show u * (u * c) = c by rw [← mul_assoc, hu2, one_mul]]
    exact ⟨V, T, L, hL, r1, r2, r3, r4, r6, fun m x y => (r7 m x y).trans (congrArg _ (weights_one hs2 hell (T x) (T y)))⟩

/-- **The value of `α` with the quantum of the carrier.** `𝓛` is a selected action, for instance the joint action of `gravity_electromagnetism` in its orientation. The waves of the carrier carry the symplectic form of that same
action (`actionOmega`, half of the form of clause 7, whose values are actions in its unit); a representation of them has one `ħ`. A source whose action turns the phase of the line by the unit character of that representation is
`ħ`, and the constant of the action in that unit is the return. -/
theorem alpha_quantum (hW : W.SingleSubstrate) (hRC : PaperI.Cited.RealCharacters) {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ D : ℝ} (h : Selected 𝓛 s c z θ) (hs : s ^ 2 = 1) (hc : c ≠ 0) (hz : z ≠ 0) (hD : D ≠ 0)
    {κ : Type} [Fintype κ] [Nonempty κ] {w : κ → ℝ} (hw : ∀ i, w i ≠ 0)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Heisenberg.Rep (actionOmega s c z D w) H) (hχ : Continuous ρ.χ) (P : (Heisenberg.formWorld W.B ρ).Part W) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ (∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) ∧ ∀ q : ℝ, (∀ t : ℝ, ρ.χ (q * t) = Complex.exp (Complex.I * t)) → q = ħ ∧
      ∀ A : PhaseCarrier W, Nonempty (ActionLine W A 𝓛 s q) → alphaPh z ħ = A.returned ∧ 137.035998 ≤ 1 / alphaPh z ħ ∧ 1 / alphaPh z ħ ≤ 137.036 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hD2 : -(D / 2) ≠ 0 := neg_ne_zero.2 (div_ne_zero hD two_ne_zero)
  obtain ⟨ħ, h0, h3, -⟩ := carrier_quantum hW hRC hw (fun _ => mul_ne_zero hD2 hc) (fun _ => mul_ne_zero hD2 (mul_ne_zero (mul_ne_zero (by norm_num) hs0) hz)) ρ hχ P
  refine ⟨ħ, h0, h3, fun q hq => ?_⟩
  have e := unit_source h0 h3 hq
  subst e
  exact ⟨rfl, fun A ⟨C⟩ => ⟨em_identification hW h hs hz C, (alpha_value hW A h hs hz C).2.2⟩⟩


/-- **The Newton coefficient of the joint action** (Theorem 5.1, the tensor coefficient), as `alpha_quantum` for `α`:
the coefficient `c_l³/(16πG_N)` of the Einstein–Hilbert density names the coefficient of the static Green tail of the
carrier, `|G_N| = (c_l³/4) · 1/(8πz)` with `z = |c|/2` (`static_newton`), and this coefficient is the gravitational
coefficient of the homogeneous cell after the handoff in the chart of the reference length `L` (`newton_fixed`):
`G_N/c_l⁴ · αħc_l/L² = (3/5)𝒟_G` and `c = −s · 5αħ/(48π𝒟_G L²)`, fixed by the static modal reciprocity of the same carrier. -/
theorem newton_coefficient (hWL : PaperI.Cited.WeylLiouville) (hW : W.SingleSubstrate) {hODE' : PaperI.Cited.ConstantCoefficientDimension}
    {M' : CarrierModel} (R : PrimitiveRealization hODE' M' 2) (e : Idx 2 ≃ Fin 4) (J : JointCarrier W R.toFlatRealization e)
    {s c z θ : ℝ} (hs : s = 1 ∨ s = -1) (hG : R.G = Matrix.diagonal fun i => if i = e.symm 0 then s else -s)
    (hflat : OnSheet s (flatG R.toFlatRealization e)) (h : Selected J.𝓛 s c z θ) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) (hc : c ≠ 0) {cl : ℝ} (hcl : cl ≠ 0)
    (A : PhaseCarrier W) (S : StaticCell W) (Rd : GravityReading W A S s c cl) :
    (∃ zt : ℝ, 0 < zt ∧ zt = |c| / 2 ∧ |newtonG s c cl| = |cl| ^ 3 / 4 * (1 / (8 * Real.pi * zt))) ∧
      newtonG s c cl = 3 / 5 * contactG A.returned * cl ^ 3 * Rd.L ^ 2 / (A.returned * Rd.ħ) ∧
      newtonG s c cl / cl ^ 4 * (A.returned * Rd.ħ * cl) / Rd.L ^ 2 = 3 / 5 * contactG A.returned ∧
      (0 < cl → A.returned ^ 2 < 3 → 0 < newtonG s c cl) ∧
      c = -s * (5 * A.returned * Rd.ħ / (48 * Real.pi * contactG A.returned * Rd.L ^ 2)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨-, -, zt, hzt, hzc, -, -, -, -, hN⟩ := static_newton hWL hW R e J hs hG hflat h hFFT hU cl
  exact ⟨⟨zt, hzt, hzc, hN⟩, newton_fixed hW hs2 hc hcl Rd⟩

end QEG.Unification.Chain
