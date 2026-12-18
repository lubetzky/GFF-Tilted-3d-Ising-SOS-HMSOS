-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPlaneSide
public import TiltedIsing.Impl.RG.WardNonvanishing
public import TiltedIsing.Impl.RG.NativeLatticeInputs
public import TiltedIsing.Impl.Height.HeightLatticeMultiplierRegularity
public import TiltedIsing.Impl.Height.HeightTestedDecomposition
import Mathlib.Tactic

/-!
# Auxiliaries of the T4 chain

Measurability of the Ward multiplier, the unit bound of the phase quotients, the plane-side
integrals against compactly supported tests, and the statement (eq. (5.73) [`eq:two-density-shell`]), the bounds on the difference `R_j = Dlat_j - Dpl_j` of the lattice and plane shell
multipliers.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

noncomputable section

local notation "Plane" => HeightTestPlane

theorem norm_conj_div_le_one (z : ℂ) : ‖conj z / z‖ ≤ 1 := by
  rw [norm_div, Complex.norm_conj]
  exact div_self_le_one _

theorem norm_div_conj_le_one (z : ℂ) : ‖z / conj z‖ ≤ 1 := by
  rw [norm_div, Complex.norm_conj]
  exact div_self_le_one _

theorem measurable_packet8WardGaussian (P : GMT20Parameters) :
    Measurable (packet8WardGaussian P) := by
  unfold packet8WardGaussian GMT20Parameters.chartInv
  fun_prop

theorem measurable_packet8WardMultiplier (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : Bool → ℂ)
    (ω₁ ω₂ : Bool) : Measurable (packet8WardMultiplier D g κ ω₁ ω₂) := by
  have hG := measurable_packet8WardGaussian (packet7C3Parameters D)
  have hL : ∀ w : ℤˣ, Measurable ((packet7C3Parameters D).dispersion w) := fun w => by
    unfold GMT20Parameters.dispersion
    fun_prop
  unfold packet8WardMultiplier
  split_ifs
  · unfold packet8WardSame
    have h1 : Measurable fun k => ((packet8WardGaussian (packet7C3Parameters D) k : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp hG
    have := hL (packet8ChiralitySign ω₁)
    fun_prop
  · unfold packet8WardMixed
    have h1 : Measurable fun k => ((packet8WardGaussian (packet7C3Parameters D) k : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp hG
    fun_prop

theorem measurable_packet8WardCoupled (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : Bool → ℂ)
    (c : Fin 3 → Bool → ℂ) (i t : Fin 3) : Measurable (packet8WardCoupled D g κ c i t) := by
  unfold packet8WardCoupled
  have := measurable_packet8WardMultiplier D g κ
  fun_prop

/-- A function that is a.e. strongly measurable and bounded on the ball against a smooth test
supported in the ball gives an integrable product. -/
theorem integrable_test_mul {r : ℝ} {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball (0 : Plane) r) {h : Plane → ℂ} {M : ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (ball (0 : Plane) r)))
    (hb : ∀ p ∈ ball (0 : Plane) r, ‖h p‖ ≤ M) :
    Integrable (fun p => (ψ p : ℂ) * h p) := by
  have hI : IntegrableOn h (ball (0 : Plane) r) := by
    refine Integrable.mono' (g := fun _ => M)
      (integrableOn_const (measure_ball_lt_top.ne)) hm ?_
    exact (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hb)
  have := integrable_smul_of_locIntOn hI.locallyIntegrableOn hψ hc hs
  simpa only [Complex.real_smul] using this

/-- **`eq:two-density-shell`** (eq. (5.73) [`eq:two-density-shell`]), for the lattice shell multipliers
`Dlat j i t = latticeMultiplier (x ↦ T.shellPair j ![(x, i), (0, t)])` of the native trajectory
and the plane shell multipliers `Dpl`, in height momentum `p` (native momentum `packet8Refl p`):
for `R_j = Dlat_j - Dpl_j ∘ packet8Refl` there are `B ≥ 0` and `b > 0` with
`|R_j(0)| ≤ B 2^{-bj}` and `|R_j(p) - R_j(0)| ≤ B 2^{-bj} min{1, |p|/s_j}` for `|p| < r`,
`s_j = infraredScale T.native.shell j`. Its producer is the statement at the concrete 
run (`Packet9MarkedBudgetCard`) together with the lemma's own first-moment and
local-sampling steps (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]). It is stated here as its CONCLUSION and not through a
placeholder for the statement. -/
def Packet8TwoDensityShell {F : Weak51.Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d) (r : ℝ)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : Prop :=
  ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ (i t : Fin 3) (j : ℕ),
    let R : Plane → ℂ := fun p =>
      latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) p -
        Dpl j i t (packet8Refl p)
    ‖R 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j ∧
    ∀ p ∈ ball (0 : Plane) r,
      ‖R p - R 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j * min 1 (‖p‖ / infraredScale T.native.shell j)

end

end TiltedIsing.Impl.RG.Weak51

