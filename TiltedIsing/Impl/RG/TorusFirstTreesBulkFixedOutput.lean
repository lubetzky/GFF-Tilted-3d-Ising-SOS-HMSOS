-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputSum
import Mathlib.Tactic

/-! # Fixed-output bulk convergence from the torus node estimates -/

public section
open Classical Filter
open scoped Topology NNReal ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The fixed-output part of the bulk limit uses the same cutoff for
all torus sequences and all normalized unitary twists. The parameters
are the actual torus and planar connected cumulant coefficients. -/
@[expose] def TorusFirstTreesBulkFixedOutputAt {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c ρ₀ : ℝ) (z : HexCoord := 0) : Prop :=
  ∀ (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori),
    Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
    ∀ (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (d : ℕ)
      (site : Fin d → HexCoord) (U : Finset (Fin (2*d))),
      Function.Injective (torusFirstTreesBulkOutput site) →
      ∀ (b : Bool), (z,b) ∈ U.image (torusFirstTreesBulkOutput site) →
      let p := torusFirstTreesBulkOutput site
      let planar (y : TorusFirstTreesBulkParameters F ρ)
          (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :=
        torusFirstTreesPlanarKernelTerm A β ξ cut L M F y.2.val c site U i
      let torus (n : ℕ) (y : TorusFirstTreesBulkParameters F ρ)
          (i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ)) :=
        ((∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
          (∏ j ∈ U, torusFirstTreesLocalOutputGauge y.1.val (p j))⁻¹) *
        torusFirstTreesTorusKernelTerm A β ξ (hT n) cut y.1.val c
          (torusFirstTreesProjectedSource (T n) F y.2.val) (quotientHex (rgPeriodLattice (T n).basis) ∘ p) U i
      (∀ y, Summable (fun i => ‖planar y i‖)) ∧
        TendstoUniformly (fun n y => ∑' i, torus n y i) (fun y => ∑' i, planar y i) atTop

/-- For every sufficiently large fixed admissible inverse temperature,
the torus node estimates give absolute convergence to the planar
connected series at each fixed rooted output, uniformly over twists
and the specified finite source polydisc (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_bulkFixedOutput_of_externalInputs {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) (w : LiquidHoneycombWeights) (c : ℝ≥0) :
    ∃ (cut : TorusFirstStepCutoff) (ρ₀ : ℝ),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ 0 < ρ₀ ∧
      ∀ᶠ β : ℝ in atTop, β ∈ A.betaRange → ∀ ξ ∈ A.parameterRange,
        TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ := by
  obtain ⟨cut,a,η,ρ₀,K,b,B,hw,hprofile,ha,hη,hρ₀,_,_,_,hB,_,hall⟩ :=
    torusFirstTrees_signedFullFootprintMass_le_of_externalInputs A hparity hexistence w c
  refine ⟨cut,ρ₀,hw,hprofile,hρ₀,?_⟩
  filter_upwards [hall] with β hβbounds
  intro hβ ξ hξ
  obtain ⟨N,hN⟩ := hβbounds hβ
  intro T hT hscale F ρ hρ hρmax L M d site U hsite root hroot
  let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
  let total := B * (δ + ENNReal.ofReal ρ)
  have hfin : total ≠ ⊤ := (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)).ne
  refine torusFirstTrees_bulkFixedOutputSum_of_reservedMass A T hT hscale β hβ ξ hξ cut hprofile
    L M c (2*a) η ρ (by positivity) hη hρ F site U hsite root hroot total hfin ?_
  have hlarge : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ ((T n).scale : ℝ) :=
    tendsto_atTop.mp hscale _
  filter_upwards [hlarge] with n hn
  intro y hy₀ hy₁ hy₂ d' out
  exact hN ξ hξ (T n) (hT n) (by exact_mod_cast hn) y hy₀ hy₁ hy₂
    ρ hρ hρmax Finset.univ d' out _

end TiltedIsing.Impl.RG
