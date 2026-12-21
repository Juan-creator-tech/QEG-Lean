module

public import QEG.PaperI.Normalization
public import QEG.PaperI.SpectralRealizations
public import QEG.PaperI.Locality

/-!
# Paper I, Lemma «Single-carrier kinetic and source normalization», composed

* `bare_source_scalar_irreducible`: the bare source of a retained block is a recorded endomorphism
  symmetric for the block comparison and commuting with the automorphisms of the block; on an
  irreducible block it is a scalar (Schur, `SpecReal.symmetric_commutant_scalar`). This replaces the
  decomposition hypothesis of `bare_source_scalar`.
* `self_calibration_from_bareness`: the prepared state of a datum read on its own block is
  `ĥ⁻¹(c g) v`; the static reflexive identity, derived from bareness
  (`static_return_from_bareness`), gives `ĥ⁻¹(c g) = 1`, hence `ĥ = c g`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

/-- **The bare source of an irreducible block is scalar.** -/
theorem bare_source_scalar_irreducible {n : ℕ} [NeZero n] {G : Type*}
    (ρ : G → Matrix (Fin n) (Fin n) ℝ)
    (hirr : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ g, ∀ w ∈ U, (ρ g).toEuclideanLin w ∈ U) → U = ⊥ ∨ U = ⊤)
    (T : Matrix (Fin n) (Fin n) ℝ) (hsym : Tᵀ = T) (hcomm : ∀ g, ρ g * T = T * ρ g) :
    ∃ c : ℝ, T = c • 1 := by
  have hT : T.toEuclideanLin.IsSymmetric := by
    rw [isSymmetric_toEuclideanLin_iff, IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym]
  have hc : ∀ g, (ρ g).toEuclideanLin ∘ₗ T.toEuclideanLin =
      T.toEuclideanLin ∘ₗ (ρ g).toEuclideanLin := by
    intro g
    rw [← toLpLin_mul_same, ← toLpLin_mul_same, hcomm g]
  obtain ⟨c, hcT⟩ := SpecReal.symmetric_commutant_scalar (fun g => (ρ g).toEuclideanLin) hirr
    T.toEuclideanLin hT hc
  refine ⟨c, toEuclideanLin.injective ?_⟩
  rw [hcT, map_smul, toLpLin_one]

/-- **Theorem «Carrier Newton–Hooke», (i), composed**: inertia and stiffness of the retained block
are recorded endomorphisms symmetric for the comparison and commuting with the automorphisms of the
irreducible block, hence real scalars (Schur), without a decomposition hypothesis. -/
theorem newton_hooke_scalars {n : ℕ} [NeZero n] {G : Type*} (ρ : G → Matrix (Fin n) (Fin n) ℝ)
    (hirr : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ g, ∀ w ∈ U, (ρ g).toEuclideanLin w ∈ U) → U = ⊥ ∨ U = ⊤)
    (Mm Km : Matrix (Fin n) (Fin n) ℝ) (hM : Mmᵀ = Mm) (hK : Kmᵀ = Km)
    (hcM : ∀ g, ρ g * Mm = Mm * ρ g) (hcK : ∀ g, ρ g * Km = Km * ρ g) :
    (∃ m : ℝ, Mm = m • 1) ∧ ∃ k : ℝ, Km = k • 1 :=
  ⟨bare_source_scalar_irreducible ρ hirr Mm hM hcM, bare_source_scalar_irreducible ρ hirr Km hK hcK⟩

/-- **Self-calibration from bareness**: the static reflexive identity, derived from bareness of
preparation and reading, applied to the prepared state `ĥ⁻¹(c g) v` of the block. -/
theorem self_calibration_from_bareness {n : ℕ} {Dst 𝓗 : Type*} (R : Set Dst)
    (ρ : (Fin n → ℝ) → Dst) (hρ : Function.Injective ρ) (hfresh : ∀ w, ρ w ∉ R)
    (dat : 𝓗 → Set Dst) (Φ : (Fin n → ℝ) → 𝓗) (D : 𝓗 → (Fin n → ℝ))
    (hprep : ∀ v, dat (Φ v) = insert (ρ v) R) (hread' : ∀ x, ρ (D x) ∈ dat x)
    (hh g : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hhu : IsUnit hh.det)
    (hDΦ' : ∀ v, D (Φ v) = (hh⁻¹ * (c • g)) *ᵥ v) :
    hh = c • g := by
  have hDΦ : (fun v => (hh⁻¹ * (c • g)) *ᵥ v) = id := by
    have := static_return_from_bareness R ρ hρ hfresh dat Φ D hprep hread'
    funext v; rw [← hDΦ' v]; exact congrFun this v
  have hread : hh⁻¹ * (c • g) = 1 := by
    ext i j
    have := congrFun hDΦ (Pi.single j 1)
    have := congrFun this i
    simp only [mulVec_single, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, MulOpposite.op_one,
      id] at this
    rw [Matrix.one_apply]
    simpa [Pi.single_apply, eq_comm] using this
  exact self_calibration hh g c hhu hread

section Strains

open QEG.FPGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The natural comparison of strains `g_b(H, H) = tr(MHMH) + b tr(MH)²`. -/
def gb (M : Matrix ι ι ℝ) (b : ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  trace (M * H * M * H) + b * trace (M * H) ^ 2

/-- The `g_b`-complement of the relabelling orbit at `k`. -/
def InComp (M : Matrix ι ι ℝ) (b : ℝ) (k : ι → ℝ) (H : Matrix ι ι ℝ) : Prop :=
  Hᵀ = H ∧ H *ᵥ (M *ᵥ k) = (-b * trace (M * H)) • k

theorem trace_vmv (M : Matrix ι ι ℝ) (k : ι → ℝ) : trace (M * vecMulVec k k) = k2 M k := by
  rw [trace_mul_vmv]; rfl

theorem vmv_mulVec' (k v : ι → ℝ) : vecMulVec k k *ᵥ v = (k ⬝ᵥ v) • k := vmv_mulVec k k v

/-- `(M k⊗k)² = q (M k⊗k)`. -/
theorem P_sq (M : Matrix ι ι ℝ) (k : ι → ℝ) :
    M * vecMulVec k k * (M * vecMulVec k k) = k2 M k • (M * vecMulVec k k) := by
  rw [mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rfl

/-- **`k ⊗ k` lies in the `g_{−1}`-complement, is a relabelling, and is `g_{−1}`-null.** -/
theorem minus_one_degenerate_matrix (M : Matrix ι ι ℝ) (k : ι → ℝ) :
    InComp M (-1) k (vecMulVec k k) ∧ vecMulVec k k = gaugeM k ((1 / 2 : ℝ) • k) ∧
      gb M (-1) (vecMulVec k k) = 0 := by
  have htr : trace (M * vecMulVec k k) = k2 M k := trace_vmv M k
  refine ⟨⟨by rw [transpose_vecMulVec], ?_⟩, ?_, ?_⟩
  · rw [vmv_mulVec', htr, neg_neg, one_mul]; rfl
  · unfold gaugeM
    ext i j; simp [vecMulVec_apply]; ring
  · unfold gb
    rw [show M * vecMulVec k k * M * vecMulVec k k = M * vecMulVec k k * (M * vecMulVec k k) by
      simp only [Matrix.mul_assoc], P_sq, trace_smul, htr, smul_eq_mul]
    ring

/-- **The DeWitt form is selected by self-calibration**: if `Q_k = q g_b` on the `g_b`-complement
(the block self-calibration identity) and the complement is a transversal of the relabelling orbit
(no nonzero `g_b`-null relabelling in it), then `b = −½`. -/
theorem dewitt_from_calibration (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (hMu : IsUnit M.det)
    (hN : 2 ≤ Fintype.card ι) (k : ι → ℝ) (hq : k2 M k ≠ 0) (b : ℝ)
    (hcal : ∀ H, InComp M b k H → -Lgen (M := M) ![-1, 2, -2, 1] k H = k2 M k * gb M b H)
    (htransv : ∀ H, InComp M b k H → (∃ ξ, H = gaugeM k ξ) → gb M b H = 0 → H = 0) :
    b = -1 / 2 := by
  have hk : k ≠ 0 := fun h => hq (by simp [h, k2])
  by_cases hb : b = -1
  · exfalso
    subst hb
    obtain ⟨hcomp, hgauge, hnull⟩ := minus_one_degenerate_matrix M k
    have := htransv _ hcomp ⟨_, hgauge⟩ hnull
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h; push Not at h; exact hk (funext h)
    have := congrFun (congrFun this i) i
    simp [vecMulVec_apply] at this
    exact hi this
  -- the strain `H = M⁻¹ + β k⊗k` of the complement, with nonzero trace
  obtain ⟨q, hqd⟩ : ∃ q, q = k2 M k := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hqd] at hq hcal
  have hb1 : 1 + b ≠ 0 := fun h => hb (by linarith)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -(b * N + 1) / (q * (1 + b)) := ⟨_, rfl⟩
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv _ hMu
  have htrH : trace (M * (M⁻¹ + β • vecMulVec k k)) = N + β * q := by
    rw [Matrix.mul_add, trace_add, hMinv, trace_one, Matrix.mul_smul, trace_smul, trace_vmv,
      smul_eq_mul, hNd, hqd]
  have hHt : (M⁻¹ + β • vecMulVec k k)ᵀ = M⁻¹ + β • vecMulVec k k := by
    rw [transpose_add, transpose_smul, transpose_nonsing_inv, hM, transpose_vecMulVec]
  have hHk : (M⁻¹ + β • vecMulVec k k) *ᵥ (M *ᵥ k) = (1 + β * q) • k := by
    rw [add_mulVec, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec, smul_mulVec,
      vmv_mulVec', smul_smul, add_smul, one_smul, hqd]
    rfl
  have hcoef : 1 + β * q = -b * (N + β * q) := by
    rw [hβ]; field_simp; ring
  have hcomp : InComp M b k (M⁻¹ + β • vecMulVec k k) := ⟨hHt, by rw [hHk, htrH, hcoef]⟩
  have hfp := fp_on_complement M hM k _ b (by rw [hcomp.2])
  have hc := hcal _ hcomp
  rw [hfp, ← hqd] at hc
  unfold gb at hc
  have htr0 : trace (M * (M⁻¹ + β • vecMulVec k k)) ≠ 0 := by
    rw [htrH]
    have : N + β * q = (N - 1) / (1 + b) := by rw [hβ]; field_simp; ring
    rw [this]
    have hN1 : (1 : ℝ) < N := by rw [hNd]; exact_mod_cast hN
    exact div_ne_zero (by linarith) hb1
  have : (2 * b + 1) * (b + 1) * (q * trace (M * (M⁻¹ + β • vecMulVec k k)) ^ 2) = 0 := by
    linear_combination -hc
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd (by linarith) hb
  · exact absurd h1 (mul_ne_zero hq (pow_ne_zero _ htr0))

/-- **The DeWitt form is indefinite on the harmonic transversal**: `h₀ = M⁻¹ + (D−2) k⊗k / q` lies
in the `g_{−½}`-complement and `𝒢(h₀, h₀) = −(D − 1)(D − 2) < 0` for `D ≥ 3`. -/
theorem dewitt_trace_line_matrix (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (hMu : IsUnit M.det)
    (k : ι → ℝ) (hq : k2 M k ≠ 0) :
    InComp M (-1 / 2) k (M⁻¹ + (((Fintype.card ι : ℝ) - 2) / k2 M k) • vecMulVec k k) ∧
      gb M (-1 / 2) (M⁻¹ + (((Fintype.card ι : ℝ) - 2) / k2 M k) • vecMulVec k k) =
        -((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) := by
  obtain ⟨q, hqd⟩ : ∃ q, q = k2 M k := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hqd, ← hDd]
  rw [← hqd] at hq
  obtain ⟨c, hcd⟩ : ∃ c, c = (D - 2) / q := ⟨_, rfl⟩
  rw [← hcd]
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv _ hMu
  have hcq : c * q = D - 2 := by rw [hcd]; field_simp
  have hMh : M * (M⁻¹ + c • vecMulVec k k) = 1 + c • (M * vecMulVec k k) := by
    rw [Matrix.mul_add, hMinv, Matrix.mul_smul]
  have htrP : trace (M * vecMulVec k k) = q := by rw [trace_vmv, hqd]
  have htr : trace (M * (M⁻¹ + c • vecMulVec k k)) = 2 * D - 2 := by
    rw [hMh, trace_add, trace_one, trace_smul, htrP, smul_eq_mul, ← hDd]
    linarith [hcq]
  refine ⟨⟨by rw [transpose_add, transpose_smul, transpose_nonsing_inv, hM, transpose_vecMulVec],
    ?_⟩, ?_⟩
  · rw [add_mulVec, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec, smul_mulVec,
      vmv_mulVec', smul_smul, htr]
    have : k ⬝ᵥ (M *ᵥ k) = q := by rw [hqd]; rfl
    rw [this, ← one_smul ℝ k, smul_smul, ← add_smul, smul_smul, mul_one]
    congr 1
    linarith [hcq]
  · unfold gb
    rw [show M * (M⁻¹ + c • vecMulVec k k) * M * (M⁻¹ + c • vecMulVec k k) =
        (M * (M⁻¹ + c • vecMulVec k k)) * (M * (M⁻¹ + c • vecMulVec k k)) by
      simp only [Matrix.mul_assoc], htr, hMh]
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      smul_mul_smul_comm, P_sq, ← hqd, trace_add, trace_add, trace_add, trace_smul, trace_smul,
      trace_smul, trace_one, htrP, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hDd]
    have : c * c * (q * q) = (D - 2) ^ 2 := by rw [← hcq]; ring
    nlinarith [this, hcq]

/-- **The DeWitt form from bareness** (Lemma «Single-carrier kinetic and source normalization»,
comparison of strains). On the symmetric-tensor block at momentum `k`, the dimensionless Hessian is
the Fierz–Pauli form (diagonal `−L(H)`) and the candidate comparison is `q_G(k) g_b` (diagonal
`q_G(k) g_b(H, H)`), each the diagonal of a pairing (`Kb`, `gB`). The prepared state of a datum `H`
of the block is fixed by stiffness/compliance duality, `Kb(Φ H, H') = gB(H, H')` on the
`g_b`-complement of the relabelling orbit (`hprepared`); preparation and reading on the own block
are bare (`hprep`, `hread`). The static reflexive identity (`static_return_from_bareness`) gives
`Φ = I`, hence the self-calibration `−L = q_G(k) g_b` on the complement; that complement is a
transversal of the orbit (`htransv`, the retained block is a chart transverse to the
relabellings), and `b = −1/2`. -/
theorem dewitt_from_bareness {Dst : Type*} (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (hMu : IsUnit M.det)
    (hN : 2 ≤ Fintype.card ι) (k : ι → ℝ) (hq : k2 M k ≠ 0) (b : ℝ)
    (R : Set Dst) (ρ : Matrix ι ι ℝ → Dst) (hρ : Function.Injective ρ) (hfresh : ∀ w, ρ w ∉ R)
    (dat : Matrix ι ι ℝ → Set Dst) (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (hprep : ∀ v, dat (Φ v) = insert (ρ v) R) (hread : ∀ x, ρ x ∈ dat x)
    (Kb gB : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ)
    (hK : ∀ H, Kb H H = -Lgen (M := M) ![-1, 2, -2, 1] k H)
    (hg : ∀ H, gB H H = k2 M k * gb M b H)
    (hprepared : ∀ H, InComp M b k H → ∀ H', InComp M b k H' → Kb (Φ H) H' = gB H H')
    (htransv : ∀ H, InComp M b k H → (∃ ξ, H = gaugeM k ξ) → gb M b H = 0 → H = 0) :
    b = -1 / 2 := by
  have hΦ : (id : Matrix ι ι ℝ → Matrix ι ι ℝ) ∘ Φ = id :=
    static_return_from_bareness R ρ hρ hfresh dat Φ id hprep hread
  refine dewitt_from_calibration M hM hMu hN k hq b (fun H hH => ?_) htransv
  have e := hprepared H hH H hH
  have hΦH : Φ H = H := congrFun hΦ H
  rw [hΦH, hK, hg] at e
  exact e

end Strains

end QEG.PaperI
