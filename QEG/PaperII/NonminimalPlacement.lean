module

public import QEG.PaperI.PrimitiveBlock
public import QEG.PaperI.Model

@[expose] public section

/-!
# Paper II, Supplement: Proposition S2.7 (placement of nonminimal gravitational terms)

* `no_primitive_tensor_mass`: the primitive Hessian symbol carries no tensor mass. If it were
  `u' · FP + m · (tr(G⁻¹HG⁻¹H) − tr(G⁻¹H)²)`, then `m = 0`: by Paper I `tensor_pole_master` it is
  `u · FP`, the Fierz–Pauli symbol vanishes at `k = 0`, and the mass term does not (at `H = G`).
  With `tensor_mass_breaks_relabelling` (the mass term is not relabelling invariant) a tensor
  mass enters only with a generated breaking of the relabelling redundancy.
* `parity_odd_excluded`: the response is natural under every automorphism of the stage
  (Paper I `resp_natural`), orientation-reversing affine relabellings included
  (`reflection_aut`, from `pullAff_aut`); a term that changes sign under such a relabelling
  therefore has coefficient zero in the unmarked response. A parity-odd or topological term enters
  only with a generated orientation, boundary or topology.
-/

namespace QEG.PaperII.Nonminimal

open Matrix QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperI.Hann

variable {n : ℕ}

/-- the Fierz–Pauli mass term with the carrier comparison `M` -/
noncomputable def fpMass (M H : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  trace (M * H * M * H) - trace (M * H) ^ 2

theorem lgen_zero_momentum (M H : Matrix (Idx n) (Idx n) ℝ) (a : Fin 4 → ℝ) :
    Lgen (M := M) a 0 H = 0 := by
  simp [Lgen, I1, I2, I3, I4, k2]

theorem fpMass_self (G : Matrix (Idx n) (Idx n) ℝ) (hG : IsUnit G.det) :
    fpMass G⁻¹ G ≠ 0 := by
  have h1 : G⁻¹ * G = 1 := nonsing_inv_mul G hG
  have hc : trace (1 : Matrix (Idx n) (Idx n) ℝ) = (n + 2 : ℝ) := by
    rw [trace_one]; simp [Idx]; ring
  simp only [fpMass, h1, Matrix.one_mul]
  rw [hc]
  have : (0 : ℝ) < (n + 2) * (n + 1) := by positivity
  nlinarith

/-- **No tensor mass in the primitive realization** (Proposition S2.7, tensor mass). -/
theorem no_primitive_tensor_mass {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
    (R : PrimitiveRealization hODE M n) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    : ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∀ u' m : ℝ,
        (∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
          symbolQ (c6 cd) k H = u' * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H +
            m * fpMass R.G⁻¹ H) → m = 0 := by
  obtain ⟨cd, hcd, u, -, hsym, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, fun u' m hmass => ?_⟩
  have h := hmass 0 R.G R.G_symm
  rw [hsym 0 R.G R.G_symm, lgen_zero_momentum, mul_zero, mul_zero,
    zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (fpMass_self R.G R.G_unit)

/-- **Curvature-grade closure** (Theorem S2.11): the primitive Hessian is a local density
(`densitySym cd = R.K`, so no Green kernel) whose symbol is `u · FP`; any further term `f` written
into it (a curvature square, a nonconstant form factor, a kernel's symbol) is a rescaling of the
Einstein term, `f = (u − u') FP`, i.e. it is matched into `ζ`; nothing else is present before a
generated datum fixes it. The coefficient `u − u'` is determined by the symbol. -/
theorem no_primitive_extra_symbol {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
    (R : PrimitiveRealization hODE M n) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, u ≠ 0 ∧ ∀ (u' : ℝ) (f : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ → ℝ),
        (∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
          symbolQ (c6 cd) k H = u' * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H + f k H) →
        ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
          f k H = (u - u') * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H := by
  obtain ⟨cd, hcd, u, hu, hsym, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, u, hu, fun u' f hf k H hH => ?_⟩
  have := hf k H hH
  rw [hsym k H hH] at this
  linarith

/-- an orientation-reversing affine relabelling is an automorphism of the stage -/
theorem reflection_aut {M : CarrierModel} (R : FlatRealization M n) (i : Idx n) :
    ∃ g ∈ M.Aut M.n, ∀ h ∈ ChartField n,
      M.relab g (R.emb h) = R.emb (pull (Pt (diagonal fun j => if j = i then -1 else 1))
        (diagonal fun j => if j = i then -1 else 1) (fun x => h (x + 0))) := by
  apply R.pullAff_aut
  rw [det_diagonal, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- **Parity-odd terms are excluded from the unmarked response** (Proposition S2.7). -/
theorem parity_odd_excluded {M : CarrierModel} (g : M.G) (hg : g ∈ M.Aut M.n)
    (Reven Rodd : M.Cfg → M.Cfg →L[ℝ] ℝ) (c : ℝ) (hdec : ∀ G, M.resp G = Reven G + c • Rodd G)
    (heven : ∀ G h, Reven (M.relab g G) (M.relab g h) = Reven G h)
    (hodd : ∀ G h, Rodd (M.relab g G) (M.relab g h) = -Rodd G h)
    (G₀ h₀ : M.Cfg) (hne : Rodd G₀ h₀ ≠ 0) : c = 0 := by
  have h := M.resp_natural g hg G₀ h₀
  rw [hdec, hdec] at h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    heven, hodd] at h
  have : c * Rodd G₀ h₀ = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_right hne

/-- **A term odd under the spatial reflection has zero primitive coefficient** (Proposition S2.7,
parity-odd terms): the reflection of the `i`-th chart axis is an automorphism `g` of the stage
acting on chart fields by pullback (`reflection_aut`), and every response term odd under that
`relab g` has coefficient zero (`parity_odd_excluded`). -/
theorem reflection_odd_excluded {M : CarrierModel} (R : FlatRealization M n) (i : Idx n) :
    ∃ g ∈ M.Aut M.n,
      (∀ h ∈ ChartField n,
        M.relab g (R.emb h) = R.emb (pull (Pt (diagonal fun j => if j = i then -1 else 1))
          (diagonal fun j => if j = i then -1 else 1) (fun x => h (x + 0)))) ∧
      ∀ (Reven Rodd : M.Cfg → M.Cfg →L[ℝ] ℝ) (c : ℝ), (∀ G, M.resp G = Reven G + c • Rodd G) →
        (∀ G h, Reven (M.relab g G) (M.relab g h) = Reven G h) →
        (∀ G h, Rodd (M.relab g G) (M.relab g h) = -Rodd G h) →
        ∀ G₀ h₀, Rodd G₀ h₀ ≠ 0 → c = 0 := by
  obtain ⟨g, hg, hpull⟩ := reflection_aut R i
  exact ⟨g, hg, hpull, fun Reven Rodd c hdec he ho G₀ h₀ hne =>
    parity_odd_excluded g hg Reven Rodd c hdec he ho G₀ h₀ hne⟩

end QEG.PaperII.Nonminimal
