module

public import Mathlib
public import QEG.Unification.PhaseBundle
public import QEG.Unification.PhaseBundleGlobal
public import QEG.Unification.LorentzCharacter
public import QEG.Generation
public import QEG.Readings

/-!
# Descent of the phase circle (Lemma 4.1)

(i) The quarter-turn of the screen of a null covector depends only on its future ray
(`screenData_smul`, `quarterTurn_ray`); it is equivariant under the rotations, the little group
commutes with it, and a rotation carrying one ray to another identifies their return circles by
the same angle, independently of the rotation (`quarterTurn_equivariant`,
`little_group_commutes`, `circle_identification`, `circle_identification_indep`, `one_circle`).

(ii) No frame of the character line is physical: the circle acts on the frames through
same-datum operations and has no fixed point (`no_physical_origin`).

(iii) Regional frames give transitions with the cocycle identity, from which the principal bundle
is glued (`RegionalFrames.cocycle`, `RegionalFrames.fibreEquiv`); the frame dependence is a
character of `SO⁺(1,3)`, hence trivial, and the bundle is homeomorphic to the product
(`frameCharacter`, `phase_bundle_trivial`, `phase_bundle_U1`): `c₁ = 0`.
-/

open Set Topology

@[expose] public section

namespace QEG.Unification

/-! ### Lemma 4.1 (i): the circles of all future null rays are one circle -/

section Screen

variable {Cov : Type*} [AddCommGroup Cov] [Module ℝ Cov]

/-- The data from which the quarter-turn of the screen of a null covector `k` is built: the
orthogonal hyperplane `k^⊥`, the line `⟨k⟩` (the screen is their quotient) and the future ray of
`k`, which fixes the orientation of the screen. -/
def screenData (B : LinearMap.BilinForm ℝ Cov) (k : Cov) :
    Submodule ℝ Cov × Submodule ℝ Cov × Set Cov :=
  (LinearMap.ker (B k), ℝ ∙ k, {v | ∃ μ : ℝ, 0 < μ ∧ v = μ • k})

/-- A positive rescaling of the covector leaves the screen, its metric and its orientation
unchanged. -/
theorem screenData_smul (B : LinearMap.BilinForm ℝ Cov) (k : Cov) {l : ℝ} (hl : 0 < l) :
    screenData B (l • k) = screenData B k := by
  have hl0 : l ≠ 0 := hl.ne'
  unfold screenData
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show LinearMap.ker (B (l • k)) = LinearMap.ker (B k)
    rw [map_smul]
    exact LinearMap.ker_smul _ _ hl0
  · show (ℝ ∙ (l • k)) = ℝ ∙ k
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 l hl0) k
  · show {v | ∃ μ : ℝ, 0 < μ ∧ v = μ • l • k} = {v | ∃ μ : ℝ, 0 < μ ∧ v = μ • k}
    ext v
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨μ * l, mul_pos hμ hl, by rw [smul_smul]⟩
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨μ / l, div_pos hμ hl, ?_⟩
      rw [smul_smul, div_mul_cancel₀ μ hl0]

/-- **The quarter-turn depends only on the future null ray** (Lemma 4.1 (i)): whatever is built
from the screen, its metric and its orientation takes the same value at `k` and at `l k`,
`l > 0`; in particular `I_{x,lk} = I_{x,k}`. -/
theorem quarterTurn_ray {E : Type*} (Q : Submodule ℝ Cov × Submodule ℝ Cov × Set Cov → E)
    (B : LinearMap.BilinForm ℝ Cov) (k : Cov) {l : ℝ} (hl : 0 < l) :
    Q (screenData B (l • k)) = Q (screenData B k) := by
  rw [screenData_smul B k hl]

end Screen

section Circles

variable {R V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G] [MulAction G R]

/-- Conjugation of an endomorphism by a unit. -/
def conjU (u : (Module.End ℝ V)ˣ) (T : Module.End ℝ V) : Module.End ℝ V :=
  (u : Module.End ℝ V) * T * ((u⁻¹ : (Module.End ℝ V)ˣ) : Module.End ℝ V)

/-- The element of angle `θ` of the return circle of the ray `r`, `exp(θ I_r) = cos θ + sin θ I_r`
for a complex structure `I_r`. -/
noncomputable def circ (J : R → Module.End ℝ V) (r : R) (θ : ℝ) : Module.End ℝ V :=
  Real.cos θ • (1 : Module.End ℝ V) + Real.sin θ • J r

/-- The circle is a group: `exp((θ+θ')I) = exp(θI) exp(θ'I)` when `I² = -1`. -/
theorem circ_add (J : R → Module.End ℝ V) (r : R) (hJ : J r * J r = -1) (θ θ' : ℝ) :
    circ J r (θ + θ') = circ J r θ * circ J r θ' := by
  unfold circ
  rw [Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hJ]
  module

variable (ρ : G →* (Module.End ℝ V)ˣ) (C : R → Set (Module.End ℝ V)) (J : R → Module.End ℝ V)

/-- **The quarter-turns are equivariant.** If the quarter-turn of each ray is the unique element of
the set `C r` of admissible complex structures of its screen (commuting with the rotations about
the ray, of the orientation of the ray), and a rotation carries the admissible structures of a ray
to those of its image, then the rotation conjugates the quarter-turn of the ray to that of the
image. -/
theorem quarterTurn_equivariant (hJ : ∀ r, J r ∈ C r ∧ ∀ T ∈ C r, T = J r)
    (hC : ∀ g r T, T ∈ C r → conjU (ρ g) T ∈ C (g • r)) (g : G) (r : R) :
    conjU (ρ g) (J r) = J (g • r) :=
  (hJ (g • r)).2 _ (hC g r _ (hJ r).1)

/-- **The little group commutes with the quarter-turn.** -/
theorem little_group_commutes (hJ : ∀ r, J r ∈ C r ∧ ∀ T ∈ C r, T = J r)
    (hC : ∀ g r T, T ∈ C r → conjU (ρ g) T ∈ C (g • r)) (h : G) (r : R) (hh : h • r = r) :
    (ρ h : Module.End ℝ V) * J r = J r * (ρ h : Module.End ℝ V) := by
  have e := quarterTurn_equivariant ρ C J hJ hC h r
  rw [hh] at e
  unfold conjU at e
  calc (ρ h : Module.End ℝ V) * J r
      = (ρ h : Module.End ℝ V) * J r * (((ρ h)⁻¹ : (Module.End ℝ V)ˣ) : Module.End ℝ V) *
          (ρ h : Module.End ℝ V) := by
        rw [mul_assoc _ _ (ρ h : Module.End ℝ V), Units.inv_mul, mul_one]
    _ = J r * (ρ h : Module.End ℝ V) := by rw [e]

/-- **The circles of two rays are identified with the same angle** (Lemma 4.1 (i)): a rotation `g`
carrying the ray `r` to `r'` conjugates `exp(θ I_r)` to `exp(θ I_{r'})`. -/
theorem circle_identification (hJ : ∀ r, J r ∈ C r ∧ ∀ T ∈ C r, T = J r)
    (hC : ∀ g r T, T ∈ C r → conjU (ρ g) T ∈ C (g • r)) (g : G) (r r' : R) (hg : g • r = r')
    (θ : ℝ) : conjU (ρ g) (circ J r θ) = circ J r' θ := by
  have e := quarterTurn_equivariant ρ C J hJ hC g r
  rw [hg] at e
  unfold circ
  rw [← e]
  unfold conjU
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]

/-- **The identification does not depend on the rotation** (Lemma 4.1 (i)): two rotations carrying
`r` to `r'` differ by an element of the little group of `r`, which commutes with `I_r`, so they
induce the same isomorphism of circles. -/
theorem circle_identification_indep (hJ : ∀ r, J r ∈ C r ∧ ∀ T ∈ C r, T = J r)
    (hC : ∀ g r T, T ∈ C r → conjU (ρ g) T ∈ C (g • r)) (g g' : G) (r r' : R) (hg : g • r = r')
    (hg' : g' • r = r') (θ : ℝ) :
    conjU (ρ g) (circ J r θ) = conjU (ρ g') (circ J r θ) := by
  rw [circle_identification ρ C J hJ hC g r r' hg, circle_identification ρ C J hJ hC g' r r' hg']

/-- **One circle at each point** (Lemma 4.1 (i)): when the rotations act transitively on the
future null rays, every circle `ℛ_{x,k}` is identified with the circle of a fixed ray `r₀` by the
same angle, the identifications compose, and they are multiplicative. -/
theorem one_circle (hJ : ∀ r, J r ∈ C r ∧ ∀ T ∈ C r, T = J r)
    (hC : ∀ g r T, T ∈ C r → conjU (ρ g) T ∈ C (g • r))
    (htrans : ∀ r r' : R, ∃ g : G, g • r = r') (r₀ r : R) :
    ∃ g : G, ∀ θ, conjU (ρ g) (circ J r₀ θ) = circ J r θ := by
  obtain ⟨g, hg⟩ := htrans r₀ r
  exact ⟨g, circle_identification ρ C J hJ hC g r₀ r hg⟩

end Circles


/-! ### Lemma 4.1 (ii): no phase origin is physical -/

/-- **No phase origin is fixed by the records** (Lemma 4.1 (ii)). If the return circle acts on
the frames `O` of the character line through same-datum operations — a homomorphism `ρ` into
the relabellings whose image lies in the automorphisms of the complete recorded data, acting on
`O` as the torsor action — and the circle is nontrivial, then no frame is physical in the sense
of the principle of generation. -/
theorem no_physical_origin {G O H : Type*} [AddGroup G] [Nontrivial G] [AddTorsor G O]
    [Group H] [MulAction H O] (S : QEG.Stage H) (ρ : Multiplicative G →* H)
    (hρ : ∀ t, ρ t ∈ S.Aut) (hact : ∀ (t : Multiplicative G) (o : O), ρ t • o =
      Multiplicative.toAdd t +ᵥ o) (o : O) : ¬ QEG.Physical S o := by
  apply QEG.no_physical_of_no_fixed S _ o
  intro o'
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  refine ⟨ρ (Multiplicative.ofAdd g), hρ _, ?_⟩
  rw [hact]
  exact no_recorded_origin hg o'

/-! ### Lemma 4.1 (iii): regional frames glue into a principal bundle -/

/-- **Regional phase frames.** An open cover of the base with a chosen region at every point,
torsor fibres `O x` of the phase group, a frame `σ i x` of the fibre at each point of each region,
and continuity of the differences of frames on overlaps (smooth regional choices). -/
structure RegionalFrames (ι B G : Type*) [TopologicalSpace B] [AddGroup G] [TopologicalSpace G]
    (O : B → Type*) [∀ x, AddTorsor G (O x)] where
  baseSet : ι → Set B
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : B → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  σ : ι → (x : B) → O x
  continuousOn_transition : ∀ i j,
    ContinuousOn (fun x => (σ j x -ᵥ σ i x : G)) (baseSet i ∩ baseSet j)

namespace RegionalFrames

variable {ι B G : Type*} [TopologicalSpace B] [AddCommGroup G] [TopologicalSpace G]
  {O : B → Type*} [∀ x, AddTorsor G (O x)] (F : RegionalFrames ι B G O)

/-- The transitions of the regional frames, `g i j x = σ j x - σ i x`. -/
def g (i j : ι) (x : B) : G := F.σ j x -ᵥ F.σ i x

theorem g_self (i : ι) (x : B) : F.g i i x = 0 := vsub_self _

theorem g_comp (i j k : ι) (x : B) : F.g j k x + F.g i j x = F.g i k x := by
  simp [g, vsub_add_vsub_cancel]

/-- **The transitions of regional frames form the cocycle of a principal bundle**
(Lemma 4.1 (iii)): the gluing data are built from the frames, not given. -/
def cocycle : PhaseCocycle ι B G where
  baseSet := F.baseSet
  isOpen_baseSet := F.isOpen_baseSet
  indexAt := F.indexAt
  mem_baseSet_at := F.mem_baseSet_at
  g := F.g
  g_self i x _ := F.g_self i x
  continuousOn_g := F.continuousOn_transition
  g_comp i j k x _ := F.g_comp i j k x

/-- The fibre of the glued bundle over `x`, read in the chart at `x`, is the torsor `O x`:
`v ↦ v - σ_{i(x)}(x)` identifies them, equivariantly for the phase group. -/
def fibreEquiv (x : B) : O x ≃ G where
  toFun v := v -ᵥ F.σ (F.indexAt x) x
  invFun h := h +ᵥ F.σ (F.indexAt x) x
  left_inv v := vsub_vadd v _
  right_inv h := vadd_vsub h _

theorem fibreEquiv_equivariant (x : B) (h : G) (v : O x) :
    F.fibreEquiv x (h +ᵥ v) = h + F.fibreEquiv x v := by
  simp [fibreEquiv, vadd_vsub_assoc]

end RegionalFrames

/-! ### Triviality in Lorentzian frames -/

namespace PhaseCocycle

variable {ι B G : Type*} [TopologicalSpace B] [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] (P : PhaseCocycle ι B G)

/-- **A cocycle with trivial transitions gives a trivial principal bundle**: the map
`(x, h) ↦ ⟨x, h⟩` is a homeomorphism from `B × G` onto the total space, equivariant for the
phase group. -/
def trivialization (h0 : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j, P.g i j x = 0) :
    B × G ≃ₜ P.core.TotalSpace where
  toFun p := ⟨p.1, p.2⟩
  invFun q := (q.proj, q.snd)
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have A : P.core.baseSet (P.core.indexAt p.1) ∈ 𝓝 p.1 :=
      IsOpen.mem_nhds (P.core.isOpen_baseSet _) (P.core.mem_baseSet_at _)
    have A' : Prod.fst ⁻¹' P.core.baseSet (P.core.indexAt p.1) ∈ 𝓝 p :=
      continuous_fst.continuousAt.preimage_mem_nhds A
    refine ((P.core.localTrivAt p.1).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
      ?_).2 ?_
    · exact A'
    · have : ContinuousOn (fun q : B × G => q) (Prod.fst ⁻¹' P.core.baseSet (P.core.indexAt p.1)) :=
        continuousOn_id
      refine (this.congr fun q hq => ?_).continuousAt A'
      simp only [mfld_simps]
      show (q.1, P.g (P.indexAt q.1) (P.indexAt p.1) q.1 + q.2) = q
      have := h0 (P.indexAt q.1) (P.indexAt p.1) q.1 ⟨P.mem_baseSet_at _, hq⟩
      rw [this, zero_add]
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have A : P.core.proj ⁻¹' P.core.baseSet (P.core.indexAt q.proj) ∈ 𝓝 q :=
      (P.core.continuous_proj.continuousAt).preimage_mem_nhds
        (IsOpen.mem_nhds (P.core.isOpen_baseSet _) (P.core.mem_baseSet_at _))
    have hs : (P.core.localTrivAt q.proj).source ∈ 𝓝 q :=
      (P.core.localTrivAt q.proj).open_source.mem_nhds
        ((P.core.localTrivAt q.proj).mem_source.2 (P.core.mem_baseSet_at q.proj))
    have hc := (P.core.localTrivAt q.proj).continuousOn_toFun.continuousAt hs
    refine hc.congr ?_
    filter_upwards [A] with q' hq'
    have := h0 (P.indexAt q'.proj) (P.indexAt q.proj) q'.proj ⟨P.mem_baseSet_at _, hq'⟩
    refine Prod.ext rfl ?_
    show P.g (P.indexAt q'.proj) (P.indexAt q.proj) q'.proj + (show G from q'.snd) =
      (show G from q'.snd)
    rw [this, zero_add]

end PhaseCocycle

/-- **Lemma 4.1 (iii), triviality.** If in trivializations given by Lorentzian frame fields the
transitions depend on the frame changes `Λ i j x` only through a homomorphism `χ` from the Lorentz
frames into the phase circle, then every transition vanishes (`lorentz_char_trivial_subgroup`)
and the glued principal bundle is homeomorphic to `B × G`, equivariantly: `c₁ = 0`. -/
theorem phase_bundle_trivial {ι B G : Type*} [TopologicalSpace B] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {O : B → Type*} [∀ x, AddTorsor G (O x)]
    (F : RegionalFrames ι B G O) (χ : Lorentz.LorH →* Multiplicative G)
    (Λ : ι → ι → B → Lorentz.LorH)
    (hχ : ∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = Multiplicative.toAdd (χ (Λ i j x))) :
    (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧
      ∃ e : B × G ≃ₜ F.cocycle.core.TotalSpace, ∀ (x : B) (h h' : G),
        (e (x, h)).proj = x ∧ (show G from (e (x, h' + h)).snd) = h' + (show G from (e (x, h)).snd) := by
  have h0 : ∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0 := by
    intro i j x hx
    rw [hχ i j x hx, Lorentz.lorentz_char_trivial_subgroup χ (Λ i j x)]
    rfl
  exact ⟨h0, F.cocycle.trivialization h0, fun x h h' => ⟨rfl, rfl⟩⟩

/-- **The phase bundle of Lemma 4.1**: regional frames of the character line of the return
circle `U(1) = ℝ/2πℤ`, glued by their transitions, trivial in Lorentzian frames. -/
theorem phase_bundle_U1 {ι B : Type*} [TopologicalSpace B] {O : B → Type*}
    [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)]
    (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O)
    (χ : Lorentz.LorH →* Multiplicative (AddCircle (2 * Real.pi)))
    (Λ : ι → ι → B → Lorentz.LorH)
    (hχ : ∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = Multiplicative.toAdd (χ (Λ i j x))) :
    Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace) :=
  ⟨(phase_bundle_trivial F χ Λ hχ).2.choose⟩


/-- **The frame dependence is a character** (Lemma 4.1 (iii)): a map from the Lorentz frame changes
to the phase circle that carries composition of frame changes to composition is a homomorphism
`χ : SO⁺(1,3) → U(1)`; it is then trivial. -/
def frameCharacter {G : Type*} [AddCommGroup G] (u : Lorentz.LorH → Multiplicative G)
    (hu1 : u 1 = 1) (hu : ∀ g h, u (g * h) = u g * u h) : Lorentz.LorH →* Multiplicative G where
  toFun := u
  map_one' := hu1
  map_mul' := hu

theorem frameCharacter_trivial {G : Type*} [AddCommGroup G] (u : Lorentz.LorH → Multiplicative G)
    (hu1 : u 1 = 1) (hu : ∀ g h, u (g * h) = u g * u h) (g : Lorentz.LorH) : u g = 1 :=
  Lorentz.lorentz_char_trivial_subgroup (frameCharacter u hu1 hu) g


/-! ### Lemma 4.1 (iii): the frame dependence is derived as a character -/

section Natural

variable {Fr O G : Type*} [AddCommGroup G] [AddTorsor G O] [MulAction Lorentz.LorH Fr]

/-- **The frame dependence is a character** (Lemma 4.1 (iii)). Let a Lorentz frame `e` at a point
induce a phase frame `φ e`, and let the construction read the carrier only through the frame
change: the difference `φ(Λ e) - φ(e)` does not depend on `e`. Then `Λ ↦ φ(Λ e) - φ(e)` is a
homomorphism from the Lorentz frames into the phase circle. -/
def frameChar (φ : Fr → O) (hnat : ∀ (Λ : Lorentz.LorH) (e e' : Fr), φ (Λ • e) -ᵥ φ e = φ (Λ • e') -ᵥ φ e')
    (e₀ : Fr) : Lorentz.LorH →* Multiplicative G where
  toFun Λ := Multiplicative.ofAdd (φ (Λ • e₀) -ᵥ φ e₀)
  map_one' := by simp
  map_mul' Λ Λ' := by
    rw [← ofAdd_add]
    congr 1
    rw [mul_smul, hnat Λ e₀ (Λ' • e₀),
      ← vsub_add_vsub_cancel (φ (Λ • Λ' • e₀)) (φ (Λ' • e₀)) (φ e₀)]

/-- **The induced phase frame does not depend on the Lorentz frame**: the character is trivial. -/
theorem phase_frame_natural (φ : Fr → O)
    (hnat : ∀ (Λ : Lorentz.LorH) (e e' : Fr), φ (Λ • e) -ᵥ φ e = φ (Λ • e') -ᵥ φ e') (Λ : Lorentz.LorH) (e : Fr) :
    φ (Λ • e) = φ e := by
  have h := Lorentz.lorentz_char_trivial_subgroup (frameChar (G := G) φ hnat e) Λ
  have h' : φ (Λ • e) -ᵥ φ e = 0 := by
    have := congrArg Multiplicative.toAdd h
    simp only [frameChar, toAdd_ofAdd, toAdd_one] at this
    exact this
  exact vsub_eq_zero_iff_eq.mp h'

end Natural

/-- **Lemma 4.1 (iii), triviality, with the character derived.** Let the Lorentz frames at each
point form a torsor of `LorH`, let each Lorentz frame induce a phase frame of the character line
naturally (the dependence on the frame is only through the frame change), and let the regional
phase frames be those induced by Lorentzian frame fields. Then every transition vanishes and the
glued principal `U(1)` bundle is homeomorphic to `B × U(1)`: `c₁ = 0`. -/
theorem phase_bundle_trivial_natural {ι B : Type*} [TopologicalSpace B] {O Fr : B → Type*}
    [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)] [∀ x, MulAction Lorentz.LorH (Fr x)]
    (htors : ∀ x (e e' : Fr x), ∃ Λ : Lorentz.LorH, Λ • e = e')
    (φ : ∀ x, Fr x → O x)
    (hnat : ∀ x (Λ : Lorentz.LorH) (e e' : Fr x), φ x (Λ • e) -ᵥ φ x e = φ x (Λ • e') -ᵥ φ x e')
    (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O) (E : ι → ∀ x, Fr x)
    (hσ : ∀ i x, F.σ i x = φ x (E i x)) :
    (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧
      Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace) := by
  have h0 : ∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0 := by
    intro i j x _
    obtain ⟨Λ, hΛ⟩ := htors x (E i x) (E j x)
    change F.σ j x -ᵥ F.σ i x = 0
    rw [hσ, hσ, ← hΛ, phase_frame_natural (φ x) (hnat x) Λ (E i x), vsub_self]
  exact ⟨h0, ⟨F.cocycle.trivialization h0⟩⟩


/-! ### The naturality of the induced phase frame, from label-freeness -/

/-- **An action commuting with the translations of an abelian torsor is a translation**: the
displacement `Λ o - o` does not depend on `o`. -/
theorem displacement_const {G O H : Type*} [AddCommGroup G] [AddTorsor G O] [Group H]
    [MulAction H O] (hcomm : ∀ (h : H) (t : G) (o : O), h • (t +ᵥ o) = t +ᵥ h • o) (h : H)
    (o o' : O) : h • o -ᵥ o = h • o' -ᵥ o' := by
  obtain ⟨t, rfl⟩ : ∃ t : G, t +ᵥ o = o' := ⟨o' -ᵥ o, vsub_vadd o' o⟩
  rw [hcomm, vadd_vsub_vadd_cancel_left]

/-- **The naturality of the induced phase frame is derived** (Lemma 4.1 (iii)). If the rule that
induces a phase frame from a Lorentz frame is label-free — relabelling the frame relabels the
induced phase frame, `φ(Λ e) = Λ φ(e)` — and the frame changes act on the phase frames commuting
with the phase circle, then `φ(Λ e) - φ(e)` does not depend on `e`. -/
theorem hnat_of_labelFree {Fr O G : Type*} [AddCommGroup G] [AddTorsor G O]
    [MulAction Lorentz.LorH Fr] [MulAction Lorentz.LorH O]
    (hcomm : ∀ (Λ : Lorentz.LorH) (t : G) (o : O), Λ • (t +ᵥ o) = t +ᵥ Λ • o)
    (φ : Fr → O) (hφ : ∀ (Λ : Lorentz.LorH) (e : Fr), φ (Λ • e) = Λ • φ e) (Λ : Lorentz.LorH)
    (e e' : Fr) : φ (Λ • e) -ᵥ φ e = φ (Λ • e') -ᵥ φ e' := by
  rw [hφ, hφ]; exact displacement_const hcomm Λ (φ e) (φ e')

/-- **Lemma 4.1 (iii), triviality, from a label-free rule.** Lorentz frames forming a torsor at each
point, a label-free rule inducing the phase frames, frame changes commuting with the phase circle,
regional phase frames induced by Lorentzian frame fields: every transition vanishes and the glued
principal `U(1)` bundle is a product. -/
theorem phase_bundle_trivial_labelFree {ι B : Type*} [TopologicalSpace B] {O Fr : B → Type*}
    [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)] [∀ x, MulAction Lorentz.LorH (Fr x)]
    [∀ x, MulAction Lorentz.LorH (O x)]
    (htors : ∀ x (e e' : Fr x), ∃ Λ : Lorentz.LorH, Λ • e = e')
    (hcomm : ∀ x (Λ : Lorentz.LorH) (t : AddCircle (2 * Real.pi)) (o : O x),
      Λ • (t +ᵥ o) = t +ᵥ Λ • o)
    (φ : ∀ x, Fr x → O x) (hφ : ∀ x (Λ : Lorentz.LorH) (e : Fr x), φ x (Λ • e) = Λ • φ x e)
    (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O) (E : ι → ∀ x, Fr x)
    (hσ : ∀ i x, F.σ i x = φ x (E i x)) :
    (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧
      Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace) :=
  phase_bundle_trivial_natural htors φ
    (fun x Λ e e' => hnat_of_labelFree (hcomm x) (φ x) (hφ x) Λ e e') F E hσ


/-- The induced phase frame is a label-free rule in the sense of the principle of generation
(`QEG.Readings.LabelFree`) exactly when it is equivariant. -/
theorem labelFree_iff_equivariant {Fr O : Type*} [MulAction Lorentz.LorH Fr]
    [MulAction Lorentz.LorH O] (φ : Fr → O) :
    QEG.Readings.LabelFree (G := Lorentz.LorH) (fun e => some (φ e)) ↔
      ∀ (Λ : Lorentz.LorH) (e : Fr), φ (Λ • e) = Λ • φ e := by
  constructor
  · intro h Λ e
    have := h Λ e
    simpa [Option.smul_some] using this
  · intro h Λ e
    simp [h, Option.smul_some]

/-- **Lemma 4.1 (iii) from the principle of generation**: if the phase frames are produced from the
Lorentz frames by a label-free rule, the principal phase bundle is trivial. -/
theorem phase_bundle_trivial_generated {ι B : Type*} [TopologicalSpace B] {O Fr : B → Type*}
    [∀ x, AddTorsor (AddCircle (2 * Real.pi)) (O x)] [∀ x, MulAction Lorentz.LorH (Fr x)]
    [∀ x, MulAction Lorentz.LorH (O x)]
    (htors : ∀ x (e e' : Fr x), ∃ Λ : Lorentz.LorH, Λ • e = e')
    (hcomm : ∀ x (Λ : Lorentz.LorH) (t : AddCircle (2 * Real.pi)) (o : O x),
      Λ • (t +ᵥ o) = t +ᵥ Λ • o)
    (φ : ∀ x, Fr x → O x)
    (hφ : ∀ x, QEG.Readings.LabelFree (G := Lorentz.LorH) (fun e => some (φ x e)))
    (F : RegionalFrames ι B (AddCircle (2 * Real.pi)) O) (E : ι → ∀ x, Fr x)
    (hσ : ∀ i x, F.σ i x = φ x (E i x)) :
    (∀ i j, ∀ x ∈ F.baseSet i ∩ F.baseSet j, F.g i j x = 0) ∧
      Nonempty (B × AddCircle (2 * Real.pi) ≃ₜ F.cocycle.core.TotalSpace) :=
  phase_bundle_trivial_labelFree htors hcomm φ
    (fun x => (labelFree_iff_equivariant (φ x)).mp (hφ x)) F E hσ

end QEG.Unification
