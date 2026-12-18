-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesSpatialActivity
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Local torus-to-planar convergence of first-integration factors

Each displacement is a planar integer coordinate. The torus factors are evaluated in
the local gauge in which the zero image is the corresponding planar factor
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- The lattices of admissible tori with diverging scales satisfy the period-escape
condition in the twisted-kernel convergence theorem. -/
noncomputable def torusFirstTreesAdmissibleTorusFamily
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : ℕ → RGTorusShape)
    (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop) : FirstStepTorusFamily where
  lattice n := rgPeriodLattice (T n).basis
  finiteQuotient n := rgBerezinCoordinateFintype (T n)
  periodsEscape := by
    intro R
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hscale) (R * (6 * D.shapeConstant)))
    refine ⟨N, fun n hn γ hγ => ?_⟩
    have hne : γ.val ≠ 0 := fun h => hγ (Subtype.ext h)
    have hlo := rgPeriodDistance_lower_of_shape (T n) D.shapeConstant D.shapeConstant_pos
      (D.bounded_shape (T n) (hT n)) γ.val γ.property hne
    have hup := (periodDistance_comparison true (realHex γ.val) 0).2
    let p := realHex γ.val
    have hx : |p.1| ≤ momentumNorm p :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg p.2])
    have hy : |p.2| ≤ momentumNorm p :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg p.1])
    have hupper : periodDistance true (realHex γ.val) 0 ≤ 2 * momentumNorm p := by
      apply hup.trans
      simpa only [coordinateLength, sub_zero, two_mul] using add_le_add hx hy
    have hR : 2 * R ≤ ((T n).scale : ℝ) / (3 * D.shapeConstant) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) D.shapeConstant_pos)).2
      nlinarith [hN n hn]
    change R ≤ momentumNorm p
    linarith [hR.trans (hlo.trans hupper)]

/-- Every finite planar position carrier embeds in the quotient eventually. The threshold
depends on the carrier but is independent of the twist. -/
theorem torusFirstTrees_eventually_injective_planarPositions
    (T : FirstStepTorusFamily) (S : Finset HexCoord) :
    ∀ᶠ n : ℕ in atTop,
      Set.InjOn (QuotientAddGroup.mk' (T.lattice n)) (S : Set HexCoord) := by
  classical
  let distance (p : HexCoord × HexCoord) : ℝ :=
    momentumNorm (((p.1 - p.2).1 : ℝ), ((p.1 - p.2).2 : ℝ))
  let B := ∑ p ∈ S ×ˢ S, distance p
  obtain ⟨N, hN⟩ := T.periodsEscape (B + 1)
  filter_upwards [eventually_ge_atTop N] with n hn x hx y hy hxy
  have hm : x - y ∈ T.lattice n := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  by_contra hne
  let γ : T.lattice n := ⟨x - y, hm⟩
  have hγ : γ ≠ 0 := fun hz =>
    hne (sub_eq_zero.mp (congrArg Subtype.val hz))
  have hsep := hN n hn γ hγ
  have hB : distance (x, y) ≤ B := by
    apply Finset.single_le_sum (f := distance)
    · intro p _
      exact Real.sqrt_nonneg _
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
  change B + 1 ≤ distance (x, y) at hsep
  linarith

/-- A fast contraction displacement or one of the two external-leg displacements
in a finite connected-expansion product. The displacement indices are independent
of the finite quotient. -/
inductive TorusFirstTreesPlanarKernelFactor
  | fast (displacement : HexCoord)
  | external (kind : Fin 2) (displacement : HexCoord)

/-- The planar kernel for a first-integration contraction or external factor. -/
noncomputable def TorusFirstTreesPlanarKernelFactor.kernel
    (D : TorusFirstStepCutoff) : TorusFirstTreesPlanarKernelFactor → HexCoord → ℂ
  | .fast _ => firstIntegrationFastKernel D.cutoff
  | .external j _ => firstIntegrationExternalKernel D.cutoff.weights
      D.profile.toFun (2 * D.cutoff.d.1) j

/-- The planar displacement of a factor. -/
def TorusFirstTreesPlanarKernelFactor.displacement :
    TorusFirstTreesPlanarKernelFactor → HexCoord
  | .fast x | .external _ x => x

/-- The individual locally gauged fast and external factors converge for any
sequence of unitary twists. -/
theorem torusFirstTrees_localKernelFactor_tendsto
    (D : TorusFirstStepCutoff) (T : FirstStepTorusFamily)
    (τ : ∀ n, AddChar (T.lattice n) ℂ) (hτ : ∀ n γ, ‖τ n γ‖ = 1)
    (factor : TorusFirstTreesPlanarKernelFactor) :
    Tendsto (fun n => firstStepTwistedImageSum (T.lattice n) (τ n)
      (factor.kernel D) factor.displacement) atTop
      (𝓝 (factor.kernel D factor.displacement)) := by
  obtain ⟨_, _, _, _, _, _, hfamily, _, _, _⟩ := torusFirstStep_twistedKernels_node D
  obtain ⟨_, _, hfast, hext⟩ := hfamily T τ hτ
  let x := factor.displacement
  let B := momentumNorm ((x.1 : ℝ), (x.2 : ℝ))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  cases factor with
  | fast p =>
      obtain ⟨N, hN⟩ := hfast B hB ε hε
      exact ⟨N, fun n hn => by
        simpa [TorusFirstTreesPlanarKernelFactor.kernel,
          TorusFirstTreesPlanarKernelFactor.displacement, dist_eq_norm] using hN n hn p le_rfl⟩
  | external j p =>
      obtain ⟨N, hN⟩ := hext j B hB ε hε
      exact ⟨N, fun n hn => by
        simpa [TorusFirstTreesPlanarKernelFactor.kernel,
          TorusFirstTreesPlanarKernelFactor.displacement, dist_eq_norm] using hN n hn p le_rfl⟩

/-- A fixed finite product of contraction and external-leg factors converges once the
coefficient has stabilized under the local lift. The coefficient equality is the
locality input, as in the proof of Theorem 5.15 [`thm:torus-first-step`]. -/
theorem torusFirstTrees_localKernelProduct_tendsto_of_localCoefficient
    {ι : Type} [Fintype ι]
    (D : TorusFirstStepCutoff) (T : FirstStepTorusFamily)
    (τ : ∀ n, AddChar (T.lattice n) ℂ) (hτ : ∀ n γ, ‖τ n γ‖ = 1)
    (factor : ι → TorusFirstTreesPlanarKernelFactor)
    (c : ℕ → ℂ) (cLimit : ℂ) (hc : ∀ᶠ n in atTop, c n = cLimit) :
    Tendsto (fun n => c n * ∏ i,
      firstStepTwistedImageSum (T.lattice n) (τ n) ((factor i).kernel D)
        (factor i).displacement) atTop
      (𝓝 (cLimit * ∏ i, (factor i).kernel D (factor i).displacement)) := by
  have hcoef : Tendsto c atTop (𝓝 cLimit) :=
    (tendsto_const_nhds (x := cLimit)).congr' (hc.mono fun _ h => h.symm)
  exact hcoef.mul (tendsto_finsetProd _ fun i _ =>
    torusFirstTrees_localKernelFactor_tendsto D T τ hτ (factor i))

/-- The threshold for a fixed finite product is uniform over the boundary
character at each size. Selecting a bad character at each bad size would
contradict convergence along that sequence of characters. -/
theorem torusFirstTrees_localKernelProduct_uniform_of_localCoefficient
    {ι : Type} [Fintype ι]
    (D : TorusFirstStepCutoff) (T : FirstStepTorusFamily)
    (factor : ι → TorusFirstTreesPlanarKernelFactor)
    (c : ℕ → ℂ) (cLimit : ℂ) (hc : ∀ᶠ n in atTop, c n = cLimit)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ θ : AddChar (T.lattice n) ℂ,
      (∀ γ, ‖θ γ‖ = 1) →
      ‖c n * (∏ i, firstStepTwistedImageSum (T.lattice n) θ ((factor i).kernel D)
        (factor i).displacement) - cLimit * (∏ i, (factor i).kernel D
          (factor i).displacement)‖ < ε := by
  classical
  let value (n : ℕ) (θ : AddChar (T.lattice n) ℂ) :=
    c n * ∏ i, firstStepTwistedImageSum (T.lattice n) θ ((factor i).kernel D)
      (factor i).displacement
  let limit := cLimit * ∏ i, (factor i).kernel D (factor i).displacement
  let bad (n : ℕ) (θ : AddChar (T.lattice n) ℂ) :=
    (∀ γ, ‖θ γ‖ = 1) ∧ ε ≤ ‖value n θ - limit‖
  let τ (n : ℕ) : AddChar (T.lattice n) ℂ :=
    if h : ∃ θ, bad n θ then Classical.choose h else 1
  have hτ : ∀ n γ, ‖τ n γ‖ = 1 := by
    intro n γ
    by_cases h : ∃ θ, bad n θ
    · simpa [τ, h] using (Classical.choose_spec h).1 γ
    · simp [τ, h]
  have ht : Tendsto (fun n => value n (τ n)) atTop (𝓝 limit) :=
    torusFirstTrees_localKernelProduct_tendsto_of_localCoefficient D T τ hτ factor c cLimit hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N, fun n hn θ hθ => ?_⟩
  change ‖value n θ - limit‖ < ε
  by_contra! hbad
  have h : ∃ θ, bad n θ := ⟨θ, hθ, hbad⟩
  have hb : bad n (τ n) := by simpa [τ, h] using Classical.choose_spec h
  exact (not_lt_of_ge hb.2) (by simpa [dist_eq_norm] using hN n hn)

/-- The determinant of each fixed local Wick matrix converges. The finite multiplier
matrix can retain a fixed interpolation parameter in the connected forest expansion. -/
theorem torusFirstTrees_localWickDeterminant_tendsto
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : TorusFirstStepCutoff) (T : FirstStepTorusFamily)
    (τ : ∀ n, AddChar (T.lattice n) ℂ) (hτ : ∀ n γ, ‖τ n γ‖ = 1)
    (x y : ι → HexCoord) (s : Matrix ι ι ℂ) :
    Tendsto (fun n => (Matrix.of fun i j => s i j *
      firstStepTwistedImageSum (T.lattice n) (τ n) (firstIntegrationFastKernel D.cutoff)
        (x i - y j)).det) atTop
      (𝓝 (Matrix.of fun i j => s i j * firstIntegrationFastKernel D.cutoff (x i - y j)).det) := by
  have hdet : Continuous (Matrix.det : Matrix ι ι ℂ → ℂ) := continuous_id.matrix_det
  apply hdet.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_const_nhds.mul
    (torusFirstTrees_localKernelFactor_tendsto D T τ hτ (.fast (x i - y j)))

end TiltedIsing.Impl.RG

end
