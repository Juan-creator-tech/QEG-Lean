module

public import Mathlib
public import QEG.PaperVN.CoupledN
public import QEG.PaperVN.EtaRemainderN

/-!
# Paper V: the coupled pole orbit and quartic flow, assembled (Supplemental Prop. S1.30)

The factors `f_n = u_n/u_0` of the step quartic enter the mass orbit, and the masses enter the
quartic flow. On the finite range `n ≤ N = n_*` both are solved together:

* `Sset`: the closed set of factor sequences of the factor window (`7/9 − 10⁻²⁴ ≤ f ≤ 1 + 10⁻²⁴`,
  `|f_n - 1| ≤ n·1.1·10⁻⁹²`);
* `Pm`: the pole orbit of the factors (`finite_existsR`);
* `uflow`: the quartic flow of the block step driven by the masses;
* `Qm`: the factors of that flow;
* `coupled_orbit`: `Qm ∘ Pm` maps `Sset` into itself and contracts with constant `1/2`
  (`factor_sensitivity`, `quartic_sensitivity`, `remainder_lip`), so there is exactly one factor
  sequence in the window whose pole orbit drives a quartic flow with exactly those factors.
-/

@[expose] public section

open Real Metric

namespace QEG.PaperVN.CoupledOrbit

open QEG.UnifN QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.PaperVN.PoleRunning
  QEG.PaperVN.Coupled QEG.PaperVN.EtaRemainder QEG.PaperVN.QuarticWindow QEG.N.Gravity
  QEG.N.Gravity.QuarticBeta QEG.N.Gravity.Shell

/-- Factor sequences on the range `n ≤ N`. -/
abbrev Fac (N : ℕ) := Fin (N + 1) → Fin 3 → ℝ

/-- Extension of a factor sequence to all `n` (constant beyond `N`). -/
def ext {N : ℕ} (x : Fac N) (i : Fin 3) : ℕ → ℝ := fun n => x ⟨min n N, by omega⟩ i

/-- The factor window on the range. -/
def Sset (N : ℕ) : Set (Fac N) :=
  {x | ∀ n : Fin (N + 1), ∀ i, 7 / 9 - 1e-24 ≤ x n i ∧ x n i ≤ 1 + 1e-24 ∧ |x n i - 1| ≤ (n : ℝ) * 1.1e-92}

theorem Sset_closed (N : ℕ) : IsClosed (Sset N) := by
  have e : Sset N = ⋂ n : Fin (N + 1), ⋂ i : Fin 3,
      ({x : Fac N | 7 / 9 - 1e-24 ≤ x n i} ∩ {x | x n i ≤ 1 + 1e-24}) ∩ {x | |x n i - 1| ≤ (n : ℝ) * 1.1e-92} := by
    ext x; simp [Sset, and_assoc]
  rw [e]
  refine isClosed_iInter fun n => isClosed_iInter fun i => ?_
  have c : Continuous fun x : Fac N => x n i := (continuous_apply i).comp (continuous_apply n)
  exact ((isClosed_le continuous_const c).inter (isClosed_le c continuous_const)).inter
    (isClosed_le ((c.sub continuous_const).abs) continuous_const)

theorem Sset_nonempty (N : ℕ) : (Sset N).Nonempty :=
  ⟨fun _ _ => 1, fun n i => ⟨by norm_num, by norm_num, by simp; positivity⟩⟩

theorem factorWin_ext {N : ℕ} {x : Fac N} (hx : x ∈ Sset N) :
    FactorWin (ext x 0) (ext x 1) (ext x 2) := by
  have one : ∀ i n, Wf (ext x i n) ∧ |ext x i n - 1| ≤ n * 1.1e-92 := fun i n => by
    obtain ⟨a, b, c⟩ := hx ⟨min n N, by omega⟩ i
    have hm : ((min n N : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left n N
    refine ⟨⟨le_trans (by norm_num) a, b⟩, c.trans ?_⟩
    simp only [Fin.val_mk] at *
    nlinarith
  exact ⟨fun n => ⟨(one 0 n).1, (one 1 n).1, (one 2 n).1⟩,
    fun n => ⟨(one 0 n).2, (one 1 n).2, (one 2 n).2⟩⟩

/-- The source quartic `(9γ, 6γ, γ)`. -/
def src (γ : ℝ) : Fin 3 → ℝ := ![9 * γ, 6 * γ, γ]

/-- The quartic flow of the block step `Blk` driven by the masses `μ`. -/
def uflow (γ : ℝ) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) (μ : (ℕ → ℝ) × (ℕ → ℝ)) :
    ℕ → Fin 3 → ℝ := fun n => Nat.rec (src γ) (fun m v => Blk m v (μ.1 m) (μ.2 m)) n

theorem uflow_zero (γ : ℝ) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) (μ : (ℕ → ℝ) × (ℕ → ℝ)) :
    uflow γ Blk μ 0 = src γ := rfl

theorem uflow_succ (γ : ℝ) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) (μ : (ℕ → ℝ) × (ℕ → ℝ))
    (n : ℕ) : uflow γ Blk μ (n + 1) = Blk n (uflow γ Blk μ n) (μ.1 n) (μ.2 n) := rfl

/-- The step equation of the flow, with the chart remainder `rem` of each step. -/
theorem uflow_step (γ : ℝ) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) (μ : (ℕ → ℝ) × (ℕ → ℝ))
    (n : ℕ) :
    let u : Fin 3 → ℕ → ℝ := fun i m => uflow γ Blk μ m i
    let ρ : Fin 3 → ℕ → ℝ := fun i m => rem (fun j => u j m) (fun j => u j (m + 1)) (μ.1 m) (μ.2 m) i
    u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μ.1 n) (μ.2 n)) 0 0 0 0 / 6 +
      ρ 0 n ∧
    u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μ.1 n) (μ.2 n)) 0 0 1 1 +
      ρ 1 n ∧
    u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μ.1 n) (μ.2 n)) 1 1 1 1 / 6 +
      ρ 2 n := by
  intro u ρ
  refine ⟨?_, ?_, ?_⟩ <;> simp [ρ, rem]

/-- **The pole orbit of the factors** (`finite_existsR`, with the remainder family `rT x`, `rS x` of
the factor sequence `x`); outside the window it is set to zero. -/
noncomputable def Pm (γ ν : ℝ) (N : ℕ) (rT rS : Fac N → ℕ → ℝ → ℝ → ℝ)
    (hrW : ∀ x, RemaindersW (rT x) (rS x)) (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    (x : Fac N) : (ℕ → ℝ) × (ℕ → ℝ) := by
  classical
  exact if hx : x ∈ Sset N then
    (Classical.choose (finite_existsR (factorWin_ext hx) hν hγ0 hγ (hrW x) N),
      Classical.choose (Classical.choose_spec (finite_existsR (factorWin_ext hx) hν hγ0 hγ (hrW x) N)))
  else (fun _ => 0, fun _ => 0)

theorem Pm_spec {γ ν : ℝ} {N : ℕ} {rT rS : Fac N → ℕ → ℝ → ℝ → ℝ}
    {hrW : ∀ x, RemaindersW (rT x) (rS x)} {hν : 2.19e-52 ≤ ν} {hγ0 : 0 < γ} {hγ : γ ≤ 5.228e-96}
    {x : Fac N} (hx : x ∈ Sset N) :
    let μ := Pm γ ν N rT rS hrW hν hγ0 hγ x
    CellFlowR γ N (ext x 0) (ext x 1) (ext x 2) μ.1 μ.2 (fun n => rT x n (μ.1 n) (μ.2 n))
      (fun n => rS x n (μ.1 n) (μ.2 n)) ∧ μ.1 N = 4 ^ N * (3 * ν) ∧ μ.2 N = 0 := by
  intro μ
  have h := Classical.choose_spec (Classical.choose_spec
    (finite_existsR (factorWin_ext hx) hν hγ0 hγ (hrW x) N))
  simp only [μ, Pm, dif_pos hx]
  exact h

/-- The factors of the quartic flow driven by the pole orbit of `x`. -/
noncomputable def Qm (γ : ℝ) (N : ℕ) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ)
    (μ : (ℕ → ℝ) × (ℕ → ℝ)) : Fac N := fun n i => uflow γ Blk μ n i / src γ i

set_option maxHeartbeats 4000000 in
/-- **The coupled orbit (Prop. S1.30 with Thm. S1.43 on `n ≤ n_*`).** Let the pole remainders depend
on the factor sequence with the bounds of `RemaindersW` and Lipschitz constant one, and let the block
step `Blk` be realized at every window point (`StepRealization`, Lemma S1.44) with its chart
remainder the real part of coordinatewise holomorphic functions of the five block parameters, of
modulus `≤ 10¹⁹γ³` on discs of radius `10²⁰γ²` (quartics) and `10²⁰γ` (masses) around a box
containing the flow window `0.7 ≤ u/src ≤ 1.1`.
Then the map `x ↦ Qm(Pm x)` (factors → pole orbit → quartic flow → factors) maps the factor window
into itself and contracts with constant `1/2`; hence there is exactly one factor sequence `x` in the
window whose pole orbit drives a quartic flow with exactly the factors `x`. -/
theorem coupled_orbit {γ ν : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hν : 2.19e-52 ≤ ν)
    {N : ℕ} (hN : N = nstar γ)
    (rT rS : Fac N → ℕ → ℝ → ℝ → ℝ) (hrW : ∀ x, RemaindersW (rT x) (rS x))
    (hrLip : ∀ x y : Fac N, ∀ n a b, 0 ≤ a → -(5 * γ) < b → b ≤ 0 →
      |rT x n a b - rT y n a b| ≤ dist x y ∧ |rS x n a b - rS y n a b| ≤ dist x y)
    (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ)
    (hreal : ∀ n < N, ∀ v μτ μS, (∀ i, src γ i / 2 ≤ v i ∧ v i ≤ 2 * src γ i) →
      -(5 * γ) ≤ μτ → -(5 * γ) ≤ μS → StepRealization γ v (Blk n v μτ μS) μτ μS)
    (lo hi : Fin 5 → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 1e19 * γ ^ 3)
    (F : ℕ → Fin 3 → (Fin 5 → ℂ) → ℂ)
    (hH : ∀ n, ∀ i, ∀ x : Fin 5 → ℝ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) → ∀ j,
      DiffContOnCl ℂ (fun w => F n i (Function.update (cpxN x) j w))
        (ball (x j : ℂ) (![1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ, 1e20 * γ] j)) ∧
      ∀ w ∈ sphere (x j : ℂ) (![1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ, 1e20 * γ] j),
        ‖F n i (Function.update (cpxN x) j w)‖ ≤ B)
    (hbox : ∀ v μτ μS, (∀ i, 0.7 * src γ i ≤ v i ∧ v i ≤ 1.1 * src γ i) → 0 ≤ μτ →
      μτ ≤ 4 ^ N * (3 * ν) → -(5 * γ) < μS → μS ≤ 0 → ∀ j, lo j ≤ par v μτ μS j ∧ par v μτ μS j ≤ hi j)
    (hremF : ∀ n < N, ∀ v μτ μS, (∀ j, lo j ≤ par v μτ μS j ∧ par v μτ μS j ≤ hi j) → ∀ i,
      (F n i (cpxN (par v μτ μS))).re = rem v (Blk n v μτ μS) μτ μS i) :
    let hγ0 : 0 < γ := by linarith
    let Φ : Fac N → Fac N := fun x => Qm γ N Blk (Pm γ ν N rT rS hrW hν hγ0 (by linarith) x)
    ∃ x ∈ Sset N, Φ x = x ∧ ∀ y ∈ Sset N, Φ y = y → y = x := by
  intro hγ0 Φ
  have hγ' : γ ≤ 5.228e-96 := hγ1
  set P := Pm γ ν N rT rS hrW hν hγ0 hγ' with hP
  -- the source and its positivity
  have s0 : src γ 0 = 9 * γ := rfl
  have s1 : src γ 1 = 6 * γ := rfl
  have s2 : src γ 2 = γ := rfl
  have spos : ∀ i, γ ≤ src γ i := fun i => by fin_cases i <;> simp [src] <;> linarith
  -- (1) along the orbit of a window point: bounds, the flow window
  have orbit : ∀ x ∈ Sset N, (∀ n ≤ N, 0 ≤ (P x).1 n ∧ (P x).1 n ≤ 4 ^ n * (3 * ν) ∧
      -(5 * γ) < (P x).2 n ∧ (P x).2 n ≤ 0) ∧
      ∀ n ≤ N, ∀ i, src γ i / 2 ≤ uflow γ Blk (P x) n i ∧ uflow γ Blk (P x) n i ≤ 2 * src γ i ∧
        src γ i * (7 / 9 - 1e-24) ≤ uflow γ Blk (P x) n i ∧
        uflow γ Blk (P x) n i ≤ src γ i * (1 + 1e-24) ∧
        src γ i * (1 - n * 1.1e-92) ≤ uflow γ Blk (P x) n i ∧
        uflow γ Blk (P x) n i ≤ src γ i * (1 + n * 1.1e-92) := by
    intro x hx
    obtain ⟨Fx, hτN, hSN⟩ := Pm_spec (hrW := hrW) (hν := hν) (hγ0 := hγ0) (hγ := hγ') hx
    have bd := finite_boundsR (factorWin_ext hx) hν hγ0 hγ' Fx hτN hSN
    refine ⟨bd, ?_⟩
    have W := carrier_window_derived γ hγ hγ1 (fun i n => uflow γ Blk (P x) n i) (P x).1 (P x).2
      ⟨rfl, rfl, rfl⟩ (fun n hn => by
        obtain ⟨a, -, b, -⟩ := bd n (by omega)
        exact ⟨by linarith, by linarith⟩)
      (fun n hn hw => by
        obtain ⟨a, -, b, -⟩ := bd n (by omega)
        rw [show (fun i => uflow γ Blk (P x) (n + 1) i) = Blk n (uflow γ Blk (P x) n) ((P x).1 n) ((P x).2 n)
          from rfl]
        exact hreal n (by omega) _ _ _ (fun i => hw i) (by linarith) (by linarith))
    intro n hn i
    exact W n (by omega) i
  -- (2) the map stays in the window
  have hmap : Set.MapsTo Φ (Sset N) (Sset N) := by
    intro x hx n i
    obtain ⟨-, W⟩ := orbit x hx
    obtain ⟨-, -, a, b, c, d⟩ := W n (by omega) i
    have hs := spos i
    have hsp : 0 < src γ i := by linarith
    simp only [Φ, Qm]
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hsp]; nlinarith
    · rw [div_le_iff₀ hsp]; linarith
    · rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hsp]; nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hsp]; nlinarith
  -- (3) contraction
  have hlip : ∀ x ∈ Sset N, ∀ y ∈ Sset N, dist (Φ x) (Φ y) ≤ (1 / 2 : NNReal) * dist x y := by
    intro x hx y hy
    set δ := dist x y with hδ
    have hδ0 : 0 ≤ δ := dist_nonneg
    obtain ⟨Fx, hτx, hSx⟩ := Pm_spec (hrW := hrW) (hν := hν) (hγ0 := hγ0) (hγ := hγ') hx
    obtain ⟨Fy, hτy, hSy⟩ := Pm_spec (hrW := hrW) (hν := hν) (hγ0 := hγ0) (hγ := hγ') hy
    have hf : ∀ n, |ext x 0 n - ext y 0 n| ≤ δ ∧ |ext x 1 n - ext y 1 n| ≤ δ ∧
        |ext x 2 n - ext y 2 n| ≤ δ := fun n => by
      have h : ∀ i, |ext x i n - ext y i n| ≤ δ := fun i => by
        have h1 := dist_le_pi_dist x y ⟨min n N, by omega⟩
        have h2 := dist_le_pi_dist (x ⟨min n N, by omega⟩) (y ⟨min n N, by omega⟩) i
        rw [Real.dist_eq] at h2
        exact h2.trans h1
      exact ⟨h 0, h 1, h 2⟩
    have bdy := (orbit y hy).1
    have sens := factor_sensitivity hγ0 hγ' hδ0 hδ0 (factorWin_ext hx) (factorWin_ext hy) hf
      (hrW x) (hrW y) (fun a b => 0 ≤ a ∧ -(5 * γ) < b ∧ b ≤ 0)
      (fun n a b hD _ => hrLip x y n a b hD.1 hD.2.1 hD.2.2) Fx Fy
      (fun n hn => by obtain ⟨a, -, b, c⟩ := bdy n hn.le; exact ⟨a, b, c⟩) (by rw [hτx, hτy]) (by rw [hSx, hSy])
    set M := 8 * γ * (16.7 * δ + δ) with hM
    have hM0 : 0 ≤ M := by positivity
    obtain ⟨bx, Wx⟩ := orbit x hx
    obtain ⟨by', Wy⟩ := orbit y hy
    have qs := quartic_sensitivity hγ hγ1 hM0 hN.le (fun i n => uflow γ Blk (P x) n i)
      (fun i n => uflow γ Blk (P y) n i)
      (fun i n => rem (fun j => uflow γ Blk (P x) n j) (fun j => uflow γ Blk (P x) (n + 1) j)
        ((P x).1 n) ((P x).2 n) i)
      (fun i n => rem (fun j => uflow γ Blk (P y) n j) (fun j => uflow γ Blk (P y) (n + 1) j)
        ((P y).1 n) ((P y).2 n) i)
      (P x).1 (P x).2 (P y).1 (P y).2 ⟨rfl, rfl, rfl⟩ (fun i => rfl)
      (fun n hn i => by obtain ⟨a, b, -⟩ := Wx n hn i; exact ⟨a, b⟩)
      (fun n hn i => by obtain ⟨a, b, -⟩ := Wy n hn i; exact ⟨a, b⟩)
      (fun n hn => by obtain ⟨a, -, b, -⟩ := bx n hn.le; exact ⟨by linarith, by linarith⟩)
      (fun n hn => by obtain ⟨a, -, b, -⟩ := by' n hn.le; exact ⟨by linarith, by linarith⟩)
      (fun n _ => uflow_step γ Blk (P x) n) (fun n _ => uflow_step γ Blk (P y) n)
      (fun n hn => by
        have bxn := bx n hn.le; have byn := by' n hn.le
        have hpow : (4 : ℝ) ^ n ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hn.le
        have hν0 : 0 ≤ ν := by linarith
        have Bx := hbox (uflow γ Blk (P x) n) ((P x).1 n) ((P x).2 n)
          (fun i => by
            obtain ⟨-, -, a, b, -⟩ := Wx n hn.le i
            have := spos i; exact ⟨by nlinarith, by nlinarith⟩) bxn.1
          (bxn.2.1.trans (by nlinarith)) bxn.2.2.1 bxn.2.2.2
        have By := hbox (uflow γ Blk (P y) n) ((P y).1 n) ((P y).2 n)
          (fun i => by
            obtain ⟨-, -, a, b, -⟩ := Wy n hn.le i
            have := spos i; exact ⟨by nlinarith, by nlinarith⟩) byn.1
          (byn.2.1.trans (by nlinarith)) byn.2.2.1 byn.2.2.2
        have L := remainder_lip hγ0 hγ' hB0 hB lo hi (F n) (hH n) (uflow γ Blk (P x) n)
          (uflow γ Blk (P y) n) ((P x).1 n) ((P x).2 n) ((P y).1 n) ((P y).2 n) Bx By
        rw [hremF n hn _ _ _ Bx, hremF n hn _ _ _ Bx, hremF n hn _ _ _ Bx, hremF n hn _ _ _ By,
          hremF n hn _ _ _ By, hremF n hn _ _ _ By] at L
        exact L)
      (fun n hn => sens n hn.le)
    -- from the quartic difference to the factor difference
    have hns := nstar_le γ hγ0
    refine dist_pi_le_iff (by positivity) |>.mpr fun n => dist_pi_le_iff (by positivity) |>.mpr fun i => ?_
    have hD := qs n (by omega)
    have hsp := spos i
    have hn' : (n : ℝ) ≤ nstar γ := by rw [← hN]; exact_mod_cast Nat.lt_succ_iff.mp n.isLt
    have hnγ : (n : ℝ) * γ ≤ 1 / 8611 := by nlinarith
    simp only [Φ, Qm, Real.dist_eq]
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < src γ i), div_le_iff₀ (by linarith)]
    have hi : |uflow γ Blk (P x) n i - uflow γ Blk (P y) n i| ≤ 4760 * γ ^ 2 * M * n := by
      have a0 := abs_nonneg (uflow γ Blk (P x) n 0 - uflow γ Blk (P y) n 0)
      have a1 := abs_nonneg (uflow γ Blk (P x) n 1 - uflow γ Blk (P y) n 1)
      have a2 := abs_nonneg (uflow γ Blk (P x) n 2 - uflow γ Blk (P y) n 2)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have key : 4760 * γ ^ 2 * M * n ≤ ((1 / 2 : NNReal) : ℝ) * δ * src γ i := by
      push_cast
      have e : 4760 * γ ^ 2 * M * n = 4760 * (8 * 17.7) * γ * δ * (γ * ((n : ℝ) * γ)) := by rw [hM]; ring
      rw [e]
      have h1 : γ * ((n : ℝ) * γ) ≤ γ * (1 / 8611) := mul_le_mul_of_nonneg_left hnγ hγ0.le
      have h2 : 4760 * (8 * 17.7) * γ * δ * (γ * ((n : ℝ) * γ)) ≤
          4760 * (8 * 17.7) * γ * δ * (γ * (1 / 8611)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 4760 * (8 * 17.7) * γ * δ * (γ * (1 / 8611)) ≤ 1 / 2 * δ * γ := by
        have : 4760 * (8 * 17.7) * γ * (1 / 8611) ≤ 1 / 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hδ0 hγ0.le)]
      nlinarith [mul_le_mul_of_nonneg_left hsp (show (0 : ℝ) ≤ 1 / 2 * δ by positivity)]
    linarith
  obtain ⟨x, hx, hfix, huniq⟩ := coupled_fixed_point (Sset_closed N) (Sset_nonempty N) hmap
    (by norm_num) hlip
  exact ⟨x, hx, hfix, huniq⟩

/-- **The pole orbit of a factor sequence is unique** (Prop. S1.30(i) with the factors of `x`): every
orbit in the domain with the same end values agrees with `Pm x` on `n ≤ N` (`factor_sensitivity` with
`δ = ε = 0`). -/
theorem pole_orbit_unique {γ ν : ℝ} {N : ℕ} {rT rS : Fac N → ℕ → ℝ → ℝ → ℝ}
    {hrW : ∀ x, RemaindersW (rT x) (rS x)} {hν : 2.19e-52 ≤ ν} {hγ0 : 0 < γ} {hγ : γ ≤ 5.228e-96}
    {x : Fac N} (hx : x ∈ Sset N) {μτ μS : ℕ → ℝ}
    (F : CellFlowR γ N (ext x 0) (ext x 1) (ext x 2) μτ μS (fun n => rT x n (μτ n) (μS n))
      (fun n => rS x n (μτ n) (μS n))) (hτ : μτ N = 4 ^ N * (3 * ν)) (hS : μS N = 0) :
    ∀ n ≤ N, μτ n = (Pm γ ν N rT rS hrW hν hγ0 hγ x).1 n ∧ μS n = (Pm γ ν N rT rS hrW hν hγ0 hγ x).2 n := by
  obtain ⟨Fx, hτN, hSN⟩ := Pm_spec (hrW := hrW) (hν := hν) (hγ0 := hγ0) (hγ := hγ) hx
  have h := factor_sensitivity hγ0 hγ le_rfl le_rfl (factorWin_ext hx) (factorWin_ext hx)
    (fun n => by simp) (hrW x) (hrW x) (fun _ _ => True) (fun n a b _ _ => by simp) F Fx (fun _ _ => trivial)
    (by rw [hτ, hτN]) (by rw [hS, hSN])
  intro n hn
  have hn' := h n hn
  simp only [mul_zero, add_zero] at hn'
  have a := abs_nonneg (μτ n - (Pm γ ν N rT rS hrW hν hγ0 hγ x).1 n)
  have b := abs_nonneg (μS n - (Pm γ ν N rT rS hrW hν hγ0 hγ x).2 n)
  constructor
  · have : |μτ n - (Pm γ ν N rT rS hrW hν hγ0 hγ x).1 n| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  · have : |μS n - (Pm γ ν N rT rS hrW hν hγ0 hγ x).2 n| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp this)

/-- The quartic flow up to step `n` uses only the masses of the steps before `n`. -/
theorem uflow_congr (γ : ℝ) (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) {μ μ' : (ℕ → ℝ) × (ℕ → ℝ)}
    {N : ℕ} (h : ∀ m < N, μ.1 m = μ'.1 m ∧ μ.2 m = μ'.2 m) : ∀ n ≤ N, uflow γ Blk μ n = uflow γ Blk μ' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [uflow_succ, uflow_succ, ih (by omega), (h m (by omega)).1, (h m (by omega)).2]

/-- **Uniqueness of the coupled pair** `(x, μ)`: if the fixed point of `x ↦ Qm(Pm x)` is unique in the
window, then every pair of a window factor sequence `y` and an orbit `μ` of the pole conditions with
the factors of `y` and the end values, whose quartic flow reproduces `y`, is that fixed point with its
pole orbit on `n ≤ N`. -/
theorem coupled_pair_unique {γ ν : ℝ} {N : ℕ} {rT rS : Fac N → ℕ → ℝ → ℝ → ℝ}
    {hrW : ∀ x, RemaindersW (rT x) (rS x)} {hν : 2.19e-52 ≤ ν} {hγ0 : 0 < γ} {hγ : γ ≤ 5.228e-96}
    (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) {x : Fac N}
    (huniq : ∀ y ∈ Sset N, Qm γ N Blk (Pm γ ν N rT rS hrW hν hγ0 hγ y) = y → y = x)
    {y : Fac N} (hy : y ∈ Sset N) {μτ μS : ℕ → ℝ}
    (F : CellFlowR γ N (ext y 0) (ext y 1) (ext y 2) μτ μS (fun n => rT y n (μτ n) (μS n))
      (fun n => rS y n (μτ n) (μS n))) (hτ : μτ N = 4 ^ N * (3 * ν)) (hS : μS N = 0)
    (hrep : Qm γ N Blk (μτ, μS) = y) :
    y = x ∧ ∀ n ≤ N, μτ n = (Pm γ ν N rT rS hrW hν hγ0 hγ x).1 n ∧
      μS n = (Pm γ ν N rT rS hrW hν hγ0 hγ x).2 n := by
  have hP := pole_orbit_unique (hrW := hrW) (hν := hν) (hγ0 := hγ0) (hγ := hγ) hy F hτ hS
  have hQ : Qm γ N Blk (Pm γ ν N rT rS hrW hν hγ0 hγ y) = y := by
    refine Eq.trans ?_ hrep
    funext n i
    unfold Qm
    rw [uflow_congr γ Blk (N := N) (μ := Pm γ ν N rT rS hrW hν hγ0 hγ y) (μ' := (μτ, μS))
      (fun m hm => ⟨(hP m hm.le).1.symm, (hP m hm.le).2.symm⟩) n (Nat.lt_succ_iff.mp n.isLt)]
  have hyx := huniq y hy hQ
  subst hyx
  exact ⟨rfl, hP⟩

end QEG.PaperVN.CoupledOrbit
