-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.IsingLaw
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Impl.Ising.JointCutoffWeightError
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
import TiltedIsing.Impl.Models.Basic

/-! # The Ising cutoff comparison on the physical height marginal -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped ENNReal

/-- The column-magnetization law of the contour-weighted, infinite-height
single-surface Gibbs measure, Proposition 6.26 [`prop:ising-joint-cutoff`]. The observations use the
same self-rooting as the frozen `isingLaw`. -/
def isingSingleSurfaceHeightLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (ℤ × ℤ → ℤ) :=
  TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
    (fun I => ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) -
      physicalRootClusterPotential β I / β)
    (fun I x => TiltedIsing.columnHeight I.1.1 x -
      TiltedIsing.columnHeight I.1.1 0) β

/-- The height marginal of the rooted-interface TV comparison of
`prop:ising-joint-cutoff` (Proposition 6.26 [`prop:ising-joint-cutoff`]). On each admissible winding
sequence the two laws are compared at the fixed cutoff in `isingLaw`. -/
def IsingJointCutoffHeightStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
          ∃ ε : ℕ+ → ℝ, Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop,
              IsProbabilityMeasure (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) ∧
              InterfaceEventTotalVariationBound
                (TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2)
                (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) (ε n)

/-- The frozen full-cylinder law is a probability law, including for
volumes below the large-period regime. -/
theorem isingLaw_isProbabilityMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (TiltedIsing.isingLaw β n Θ₁ Θ₂) := by
  let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  let S : Set (TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) := Set.univ
  have hfinite : Finite (TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :=
    TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M
  letI : Finite (TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) := hfinite
  letI : Fintype S := Fintype.ofFinite _
  have hnonempty : S.Nonempty := by
    obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
    exact ⟨⟨σ, hσ⟩, Set.mem_univ _⟩
  apply TiltedIsing.gibbsLaw_isProbabilityMeasure_of_summable _ _ _ _
    (hasSum_fintype _).summable hnonempty

/-- Cylinder convergence transfers through the vanishing cutoff comparison.
The argument only uses the height marginal, so every height cylinder
inherits the same bound. -/
theorem isingHeightConvergesLocally_of_cutoffTV
    {β : ℝ} {Θ : ℕ+ → ℕ+ × ℕ+} {μ : ProbabilityMeasure (ℤ × ℤ → ℤ)}
    {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ n in atTop,
      IsProbabilityMeasure (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) ∧
      InterfaceEventTotalVariationBound
        (TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2)
        (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) (ε n))
    (hlocal : TiltedIsing.ConvergesLocally
      (fun n ↦ isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) μ) :
    TiltedIsing.ConvergesLocally (fun n ↦ TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2) μ := by
  intro A η
  let E : Set (ℤ × ℤ → ℤ) := {h | ∀ x ∈ A, h x = η x}
  have hE : MeasurableSet E := by
    rw [show E = (⋂ x ∈ A, {h : ℤ × ℤ → ℤ | h x = η x}) by ext h; simp [E]]
    exact MeasurableSet.iInter (fun x => MeasurableSet.iInter
      (fun _ => measurableSet_eq_fun (measurable_pi_apply x) measurable_const))
  let f (n : ℕ+) := TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2 E
  let g (n : ℕ+) := isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2 E
  have hμfinite : (μ : Measure (ℤ × ℤ → ℤ)) E ≠ ∞ := measure_ne_top _ _
  have hg : Tendsto (fun n => (g n).toReal) atTop (𝓝 ((μ : Measure _) E).toReal) :=
    (ENNReal.tendsto_toReal hμfinite).comp (hlocal A η)
  have hdiff : Tendsto (fun n => (f n).toReal - (g n).toReal) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hε
    exact hcut.mono (fun n hn => by simpa only [Real.norm_eq_abs] using hn.2 E hE)
  have hfreal : Tendsto (fun n => (f n).toReal) atTop (𝓝 ((μ : Measure _) E).toReal) := by
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using hdiff.add hg
  have hf : ∀ n, f n ≠ ∞ := by
    intro n
    letI := isingLaw_isProbabilityMeasure β n (Θ n).1 (Θ n).2
    exact measure_ne_top _ _
  exact (ENNReal.tendsto_toReal_iff hf hμfinite).mp hfreal

end TiltedIsing.Impl.Transfer
end
