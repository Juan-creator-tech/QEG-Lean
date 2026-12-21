module

public import QEG.PaperI.Persistence
public import QEG.PaperI.JointSelection

/-!
# Paper I, Theorem «Persistence is the recurrence of the primitive return»: the return on the
retained block, assembled

On the retained block `W` the return is `R(s) = exp(sB)`. From

* (i) naturality of the return generator under the unmarked automorphisms (a continuous
  character with values `±1`, trivial on the connected identity component: `character_trivial_on_connected`),
* (ii) preservation of the recorded inertia form,
* (iii) nontriviality of the return,
* irreducibility of the block (pole content one) and the history equation `M ü + K u = 0` for one
  returned datum,
* Schur's lemma and Frobenius' theorem (cited): the commutant of an irreducible block embeds in `ℍ`,

it follows that the return is periodic, `B² = −ω²`, every orbit of the return is a history, and
`K = ω² M` with `ω² > 0`.
-/

@[expose] public section

namespace QEG.PaperI

open scoped Quaternion

/-- **Schur's lemma and Frobenius' theorem** (cited, Bröcker–tom Dieck): the commutant of an
irreducible set of operators on a nonzero finite-dimensional real space is a real division algebra,
hence (Frobenius) isomorphic to `ℝ`, `ℂ` or `ℍ`; in each case it embeds in `ℍ` as an `ℝ`-algebra. -/
def Cited.SchurFrobenius : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
    (S : Set (W →L[ℝ] W)),
    (∀ U : Submodule ℝ W, (∀ T ∈ S, ∀ w ∈ U, T w ∈ U) → U = ⊥ ∨ U = ⊤) →
    ∃ ψ : Subalgebra.centralizer ℝ S →ₐ[ℝ] ℍ[ℝ], Function.Injective ψ

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Nontrivial W]

/-- A history of the retained datum: a twice differentiable curve solving `M ü + K u = 0`. -/
def IsHistory (Mo Ko : W →L[ℝ] W) (f : ℝ → W) : Prop :=
  ∃ f' f'' : ℝ → W, (∀ s, HasDerivAt f (f' s) s) ∧ (∀ s, HasDerivAt f' (f'' s) s) ∧
    ∀ s, Mo (f'' s) + Ko (f s) = 0

theorem orbit_hasDerivAt (B : W →L[ℝ] W) (w : W) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B) w) (NormedSpace.exp (s • B) (B w)) s := by
  have h := hasDerivAt_exp_smul_const B s
  have := h.clm_apply (hasDerivAt_const s w)
  simpa using this

theorem orbit_history_eq (Mo Ko B : W →L[ℝ] W) (w : W)
    (h : IsHistory Mo Ko fun s => NormedSpace.exp (s • B) w) : Mo (B (B w)) + Ko w = 0 := by
  obtain ⟨f', f'', h1, h2, h3⟩ := h
  have e1 : ∀ s, f' s = NormedSpace.exp (s • B) (B w) := fun s =>
    (h1 s).unique (orbit_hasDerivAt B w s)
  have e2 : f'' 0 = NormedSpace.exp ((0 : ℝ) • B) (B (B w)) := by
    have := h2 0
    rw [show f' = fun s => NormedSpace.exp (s • B) (B w) from funext e1] at this
    exact this.unique (orbit_hasDerivAt B (B w) 0)
  have := h3 0
  simpa [e2] using this

/-- **The return on the retained block is periodic and fixes the normal form.** -/
theorem retained_return (hSF : Cited.SchurFrobenius)
    {X : Type*} [TopologicalSpace X] (ρ : X → W →L[ℝ] W) (𝒢 : Set X)
    (hirr : ∀ U : Submodule ℝ W, (∀ x ∈ 𝒢, ∀ w ∈ U, ρ x w ∈ U) → U = ⊥ ∨ U = ⊤)
    (h𝒢 : IsPreconnected 𝒢) {x₀ : X} (hx₀ : x₀ ∈ 𝒢)
    (B : W →L[ℝ] W) (χ : X → ℝ) (hχc : ContinuousOn χ 𝒢) (hχv : ∀ x ∈ 𝒢, χ x = 1 ∨ χ x = -1)
    (hχ1 : χ x₀ = 1) (hnat : ∀ x ∈ 𝒢, ρ x * B = χ x • (B * ρ x))
    (Mf : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hMf : Mf ≠ 0)
    (hpres : ∀ (s : ℝ) v w, Mf (NormedSpace.exp (s • B) v) (NormedSpace.exp (s • B) w) = Mf v w)
    (hB : B ≠ 0) (Mo Ko : W →L[ℝ] W) (hρM : ∀ x ∈ 𝒢, ρ x * Mo = Mo * ρ x)
    (hρK : ∀ x ∈ 𝒢, ρ x * Ko = Ko * ρ x) {u₀ : W} (hu₀ : u₀ ≠ 0)
    (hhist : IsHistory Mo Ko fun s => NormedSpace.exp (s • B) u₀) :
    ∃ ω2 : ℝ, 0 < ω2 ∧ B * B = (-ω2) • (1 : W →L[ℝ] W) ∧ Ko = ω2 • Mo ∧
      (∀ w, IsHistory Mo Ko fun s => NormedSpace.exp (s • B) w) := by
  -- (i) the character is trivial on the connected group: the return commutes with it
  have hχ : ∀ x ∈ 𝒢, χ x = 1 := character_trivial_on_connected h𝒢 χ hχc hχv hx₀ hχ1
  have hcomm : ∀ x ∈ 𝒢, ρ x * B = B * ρ x := fun x hx => by rw [hnat x hx, hχ x hx, one_smul]
  set S : Set (W →L[ℝ] W) := ρ '' 𝒢
  have hirrS : ∀ U : Submodule ℝ W, (∀ T ∈ S, ∀ w ∈ U, T w ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun U hU => hirr U fun x hx w hw => hU _ ⟨x, hx, rfl⟩ w hw
  obtain ⟨ψ, hψ⟩ := hSF W S hirrS
  have hBmem : B ∈ (Subalgebra.centralizer ℝ S) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, hx, rfl⟩; exact hcomm x hx
  set Bd : (Subalgebra.centralizer ℝ S) := ⟨B, hBmem⟩
  set q : ℍ[ℝ] := ψ Bd
  letI : NormedAlgebra ℚ (Subalgebra.centralizer ℝ S) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ _
  haveI : CompleteSpace (Subalgebra.centralizer ℝ S) := FiniteDimensional.completeSpace ℝ _
  have hψc : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ.toLinearMap
  have hval : ∀ s : ℝ, (NormedSpace.exp (s • Bd) : (Subalgebra.centralizer ℝ S)).1 = NormedSpace.exp (s • B) := fun s => by
    have := NormedSpace.map_exp (Subalgebra.val (Subalgebra.centralizer ℝ S))
      continuous_subtype_val (s • Bd)
    exact this.trans rfl
  have hψexp : ∀ s : ℝ, ψ (NormedSpace.exp (s • Bd)) = NormedSpace.exp (s • q) := fun s => by
    rw [NormedSpace.map_exp ψ hψc]; congr 1; exact ψ.toLinearMap.map_smul s Bd
  -- (ii) the inertia form is preserved: transfer to `ℍ`
  have hinvq : ∀ s : ℝ, ∀ lam : ℝ, 0 < lam → NormedSpace.exp (s • q) = (lam : ℍ[ℝ]) →
      ∀ v w, Mf (lam • v) (lam • w) = Mf v w := by
    intro s lam _ he v w
    have h1 : NormedSpace.exp (s • Bd) = algebraMap ℝ (Subalgebra.centralizer ℝ S) lam := by
      apply hψ
      rw [hψexp, he, AlgHom.commutes]; rfl
    have h2 : NormedSpace.exp (s • B) = lam • (1 : W →L[ℝ] W) := by
      rw [← hval, h1]; rfl
    have := hpres s v w
    rwa [h2] at this
  -- (iii) nontrivial return
  have hq0 : q ≠ 0 := by
    intro h
    apply hB
    have : Bd = 0 := hψ (by rw [map_zero]; exact h)
    exact congrArg Subtype.val this
  obtain ⟨-, hpos, hsq⟩ := persistence_return Mf hMf q hinvq hq0
  set ω2 := ‖q‖ ^ 2
  have hBB : B * B = (-ω2) • (1 : W →L[ℝ] W) := by
    have : Bd * Bd = algebraMap ℝ (Subalgebra.centralizer ℝ S) (-ω2) := by
      apply hψ; rw [map_mul, AlgHom.commutes]; exact hsq
    have := congrArg Subtype.val this
    simpa [Algebra.algebraMap_eq_smul_one] using this
  -- every orbit of the return is a history (irreducibility)
  have hall : ∀ w, IsHistory Mo Ko fun s => NormedSpace.exp (s • B) w := by
    intro w
    refine orbits_are_histories (G := 𝒢) (fun x => (ρ x : W →L[ℝ] W).toLinearMap) ?_
      (fun s => (NormedSpace.exp (s • B) : W →L[ℝ] W).toLinearMap) (IsHistory Mo Ko) ?_ ?_ ?_ ?_ ?_
      hu₀ hhist w
    · intro U hU; exact hirr U fun x hx w hw => hU ⟨x, hx⟩ w hw
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _,
        fun _ => by simp⟩
    · rintro f g ⟨f', f'', h1, h2, h3⟩ ⟨g', g'', k1, k2, k3⟩
      exact ⟨f' + g', f'' + g'', fun s => (h1 s).add (k1 s), fun s => (h2 s).add (k2 s),
        fun s => by simp only [Pi.add_apply, map_add]; rw [add_add_add_comm, h3, k3, add_zero]⟩
    · rintro c f ⟨f', f'', h1, h2, h3⟩
      exact ⟨c • f', c • f'', fun s => (h1 s).const_smul c, fun s => (h2 s).const_smul c,
        fun s => by simp only [Pi.smul_apply, map_smul]; rw [← smul_add, h3, smul_zero]⟩
    · rintro ⟨x, hx⟩ s w
      have hc : NormedSpace.exp (s • B) * ρ x = ρ x * NormedSpace.exp (s • B) := by
        have : Commute (ρ x) B := (hcomm x hx)
        exact ((this.smul_right s).exp_right).eq.symm
      simpa using congrArg (fun T : W →L[ℝ] W => T w) hc
    · rintro ⟨x, hx⟩ f ⟨f', f'', h1, h2, h3⟩
      refine ⟨fun s => ρ x (f' s), fun s => ρ x (f'' s), fun s => (ρ x).hasFDerivAt.comp_hasDerivAt
        s (h1 s), fun s => (ρ x).hasFDerivAt.comp_hasDerivAt s (h2 s), fun s => ?_⟩
      have eM := congrArg (fun T : W →L[ℝ] W => T (f'' s)) (hρM x hx)
      have eK := congrArg (fun T : W →L[ℝ] W => T (f s)) (hρK x hx)
      simp only [ContinuousLinearMap.mul_apply] at eM eK
      show Mo (ρ x (f'' s)) + Ko (ρ x (f s)) = 0
      rw [← eM, ← eK, ← map_add, h3, map_zero]
  -- the normal form `K = ω² M`
  have hKM : Ko = ω2 • Mo := by
    ext w
    have h := orbit_history_eq Mo Ko B w (hall w)
    have hb : B (B w) = (-ω2) • w := by
      have := congrArg (fun T : W →L[ℝ] W => T w) hBB; simpa using this
    rw [hb, map_smul] at h
    simp only [ContinuousLinearMap.smul_apply]
    linear_combination (norm := module) h
  exact ⟨ω2, hpos, hBB, hKM, hall⟩

end QEG.PaperI
