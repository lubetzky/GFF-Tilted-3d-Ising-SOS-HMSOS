-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualRepin

/-! # Reanchoring ordered quadratic tests before the Fourier readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

/-- The white-first Fourier pairing is the negative of the reanchored
black-first pairing, including the Fermi character of the translated
word. The reindexing acts on the displacement only. -/
theorem physicalT3_uvPlanarTaggedResidual_swap_pinnedFourier
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → Raw)
    (J : JetKernel p) (hJ : K 0 = J.value)
    (u v : JetLeg) (ψ : (Fin 1 → Pt) → ℂ) :
    (∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
      ψ t.1 * physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 ![v,u] (Fin.cons 0 t.1)) =
    -(∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
      (ψ (-t.1) * renormalizedLatticeCharacter (jetWordMomentum p (![u,v] : Fin 2 → JetLeg)) (-t.1 0)) *
        physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 ![u,v] (Fin.cons 0 t.1)) := by
  let e := Equiv.prodCongr (Equiv.neg (Fin 1 → Pt)) (Equiv.refl OrderedFieldRoot)
  rw [← e.tsum_eq, ← tsum_neg]
  refine tsum_congr fun t => ?_
  have hCons (x : Fin 1 → Pt) : (Fin.cons 0 x : Fin 2 → Pt) = ![0,x 0] := by
    funext l
    fin_cases l <;> rfl
  simp only [e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply, Equiv.refl_apply, hCons, Pi.neg_apply]
  rw [physicalT3_uvPlanarTaggedResidual_swap_repin g K J hJ]
  ring

/-- Same-flavour black and white slots have zero net Fermi momentum,
independently of their derivative labels. -/
theorem physicalT3_uvPlanarResidual_sameFlavor_wordMomentum
    (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (a b : JetMultiIndex) :
    jetWordMomentum p (![(jetBlackLabel w,a), (jetWhiteLabel w,b)] : Fin 2 → JetLeg) = 0 := by
  fin_cases w <;> simp [jetWordMomentum, Fin.sum_univ_two, infraredSignedMomentum, infraredLabelFlavor,
    jetBlackLabel, jetWhiteLabel]

end TiltedIsing.Impl.RG.Packet3
