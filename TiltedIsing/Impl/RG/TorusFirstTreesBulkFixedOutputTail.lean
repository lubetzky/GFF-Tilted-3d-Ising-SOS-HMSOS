-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkKernelTerms
import Mathlib.Tactic

/-! # Absolute tails at fixed external legs -/

public section
open Classical Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge

/-- The positive rooted reserve bounds any subseries at a fixed output.
The subseries retains its exact Taylor factorial. -/
theorem torusFirstTrees_fixedOutputTail_le
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (A : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c s η ρ R L : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (source : RGTorusEdgeOrbit T → ℂ) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (U : Finset (Fin (2*d))) (hU : out.symm root ∈ U)
    (bad : Set (FirstTreeInputTupleIndex (TorusFirstTreesInput T F))) :
    let Γ := rgPeriodLattice T.basis
    let ell := torusFirstTreesQuotientTreeLength Γ Prod.fst
    let base (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p
    (∀ i ∈ bad, R ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) ∨
      L ≤ ell ((Finset.univ.biUnion fun v => torusFirstTreesInputSupport (i.2 v)) ∪ U.image out)) →
    (∑' i : bad, ENNReal.ofReal
      ‖torusFirstTreesTorusKernelTerm A β ξ hT cut y c source out U i.val‖) ≤
        (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-s*L))) *
          torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  intro Γ ell base hbad
  let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T F)
  let test (i : J) (V : Finset (Fin (2*d))) : ℝ≥0∞ :=
    if out.symm root ∈ V ∧
      (R ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) ∨
        L ≤ ell ((Finset.univ.biUnion fun v => torusFirstTreesInputSupport (i.2 v)) ∪ V.image out))
    then ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base source V‖ *
      Real.exp (0 * ell (V.image out))) else 0
  let majorant (i : J) := (∑ V : Finset (Fin (2*d)), test i V) / ((i.1+1).factorial : ℝ≥0∞)
  have hb := torusFirstTrees_actualKernelTail_le_of_reservedMass cut y c 0 s η ρ R L
    le_rfl (by simpa using hs) hη hρ out base root source hsource
  have hb' : (∑' i, majorant i) ≤
      (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-s*L))) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
    simpa only [majorant,test,mul_zero,sub_zero] using hb
  refine le_trans ?_ (le_trans (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun i : bad => i.val) Subtype.val_injective majorant) hb')
  apply ENNReal.tsum_le_tsum
  intro i
  change ENNReal.ofReal ‖torusFirstTreesTorusKernelTerm A β ξ hT cut y c source out U i.val‖ ≤
    (∑ V : Finset (Fin (2*d)), test i.val V) / ((i.val.1+1).factorial : ℝ≥0∞)
  have hi :
      test i.val U = ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient cut y c out
        i.val.2 base source U‖ := by
    have hcond : out.symm root ∈ U ∧
        (R ≤ ∑ v, ((torusFirstTreesInputSupport (i.val.2 v)).card : ℝ) ∨
          L ≤ ell ((Finset.univ.biUnion fun v => torusFirstTreesInputSupport (i.val.2 v)) ∪ U.image out)) :=
      ⟨hU,hbad i.val i.property⟩
    simp only [test,if_pos hcond,zero_mul,Real.exp_zero,mul_one]
  rw [torusFirstTreesTorusKernelTerm,norm_div,Complex.norm_natCast,ENNReal.ofReal_div_of_pos
    (by exact_mod_cast Nat.factorial_pos (i.val.1+1)),ENNReal.ofReal_natCast]
  change ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.val.2 base source U‖ /
    _ ≤ _
  rw [← hi]
  apply ENNReal.div_le_div_right
  exact Finset.single_le_sum (f := test i.val) (fun _ _ => bot_le) (Finset.mem_univ U)

/-- With unit phase the fixed output terms have the same norms after
aligning the local gauge. -/
theorem torusFirstTrees_localPhase_norm {d : ℕ} (y : Fin 3 → ℂ)
    (out : Fin (2*d) → HexVertex) (U : Finset (Fin (2*d))) :
    ‖(∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j))⁻¹‖ = 1 := by
  rw [norm_mul,norm_inv,norm_prod,norm_prod]
  have hp : ∀ j ∈ U, ‖torusFirstTreesPlanarOutputSign j‖ = 1 := by
    intro j _
    unfold torusFirstTreesPlanarOutputSign
    split <;> simp
  have hq : ∀ j ∈ U, ‖torusFirstTreesLocalOutputGauge y (out j)‖ = 1 := by
    intro j _
    exact torusFirstTrees_localOutputGauge_norm y (out j)
  rw [Finset.prod_congr rfl hp,Finset.prod_congr rfl hq]
  simp

end TiltedIsing.Impl.RG
