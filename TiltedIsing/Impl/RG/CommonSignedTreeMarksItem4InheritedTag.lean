-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedAddress

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedAddress
import TiltedIsing.Impl.RG.CommonSignedTreeMarksAffineEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSuffixAmplitude
import Mathlib.Tactic

/-! # A distinguished suffix is a subfamily of the tagged ordinary step -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_inheritedAddress_tagged (D : KernelChart) {j : ℕ} {I M : Type}
    (H : Hist (j + 1)) (K : I → JetKernel D.p) (L : M → JetKernel D.p)
    (g : JetKernelOneStepPairingData D.p) (i : SingleMarkStepIx I M) :
    let R : KernelRoots D.p := ⟨I ⊕ M, Sum.elim K L, fun a => a.isRight⟩
    let U := D.rootInput H (R.insert (D.oldLocal H))
    (U.contract g).initialR (item4InheritedAddress i) = true := by
  intro R U
  rcases i with i | (i | ⟨n, d, slot, m, siblings⟩)
  · rfl
  · rfl
  · apply decide_eq_true
    refine ⟨slot, ?_⟩
    let ch (i : Fin (n + 1)) : U.Ix := item4Incoming_injectOrdinary (siblings i)
    change U.initialR (Fin.insertNth (α := fun _ => U.Ix) slot
      (item4Incoming_injectMarked m) ch slot) = true
    exact (congrArg U.initialR
      (Fin.insertNth_apply_same (α := fun _ => U.Ix) slot (item4Incoming_injectMarked m) ch)).trans rfl

/-- A canonical inherited mark, with its ordered distinguished slot,
injects into the ordinary contraction that tags exactly the appended
marked inputs. Rescaling those inputs pays a single linear factor, even
when several of the ordinary siblings have equal physical labels. -/
theorem KernelChart.item4_inheritedTrimMass_le_of_tagged
    (D : KernelChart) {j : ℕ} {I M : Type} (H : Hist (j + 1))
    (K : I → JetKernel D.p) (L : M → JetKernel D.p) (tag : I → Bool)
    (g : JetKernelOneStepPairingData D.p) (κ b c : ℝ) (hc : 0 ≤ c) :
    let s := infraredScale D.shell (j + 2)
    let ζ := 1 + KernelChart.z H
    let R : KernelRoots D.p := ⟨I, K, tag⟩
    let R' : KernelRoots D.p := ⟨I ⊕ M, Sum.elim K (fun i => (L i).smul (c : ℂ)), fun i => i.isRight⟩
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let U' := D.rootInput H (R'.insert (D.oldLocal H))
    let O := U'.contract g
    ENNReal.ofReal c * (∑' i : SingleMarkStepIx I M,
      wickJoinedNormAt (D.rem (j + 2) (U.endpointMarkedContract g (fun m => (L m).normalize ζ) i))
        κ b s) ≤
      ∑' i : {i : O.Ix // O.initialR i = true},
        wickJoinedNormAt (D.rem (j + 2) (O.term i.val)) κ b s ∧
    ENNReal.ofReal c * (∑' i : SingleMarkStepIx I M,
      (U.endpointMarkedContract g (fun m => (L m).normalize ζ) i).normAt κ b s) ≤
      ∑' i : {i : O.Ix // O.initialR i = true}, (O.term i.val).normAt κ b s := by
  intro s ζ R R' U U' O
  let e (i : SingleMarkStepIx I M) : {i : O.Ix // O.initialR i = true} :=
    ⟨item4InheritedAddress i, item4_inheritedAddress_tagged D H K (fun i => (L i).smul (c : ℂ)) g i⟩
  have he : Function.Injective e :=
    fun _ _ h => item4InheritedAddress_injective (congrArg Subtype.val h)
  let F (i : {i : O.Ix // O.initialR i = true}) :=
    wickJoinedNormAt (D.rem (j + 2) (O.term i.val)) κ b s
  have hN (m : M) : ((L m).smul (c : ℂ)).normalize ζ =
      ((L m).normalize ζ).smul (c : ℂ) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.normalize, JetKernel.smul]
    ring
  have hterm (i : SingleMarkStepIx I M) :
      O.term (e i).val = (U.endpointMarkedContract g (fun m => (L m).normalize ζ) i).smul (c : ℂ) := by
    calc
      _ = U.endpointMarkedContract g (fun m => ((L m).smul (c : ℂ)).normalize ζ) i := by
        exact D.item4InheritedAddress_term H K (fun m => (L m).smul (c : ℂ)) tag g i
      _ = _ := by
        simp only [hN]
        exact U.item4_endpointMarkedContract_smul g (fun m => (L m).normalize ζ) (c : ℂ) i
  constructor
  · rw [← ENNReal.tsum_mul_left]
    refine (tsum_congr (g := fun i => F (e i)) (fun i => ?_)).le.trans
      (ENNReal.tsum_comp_le_tsum_of_injective he F)
    simp only [F, hterm, D.rem_smul, wickJoinedNormAt_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  · let Fraw (i : {i : O.Ix // O.initialR i = true}) := (O.term i.val).normAt κ b s
    rw [← ENNReal.tsum_mul_left]
    refine (tsum_congr (g := fun i => Fraw (e i)) (fun i => ?_)).le.trans
      (ENNReal.tsum_comp_le_tsum_of_injective he Fraw)
    simp only [Fraw, hterm, JetKernel.smul_normAt, Complex.norm_real, Real.norm_of_nonneg hc]

end TiltedIsing.Impl.RG.Packet3
