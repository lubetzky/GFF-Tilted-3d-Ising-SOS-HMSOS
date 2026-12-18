-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
public import TiltedIsing.Impl.RG.JetKernelTrimLocalCongruence
import Mathlib.Tactic

/-! # The signed carry and contraction split for a sampled step -/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized irrelevant carry appears once, while the trimming
operator applies separately to the two contracted root roles. The
finiteness premises are only the domains of the proved additivity
theorem and are discharged by the one-step norm bounds. -/
theorem jetCanonical_trimmed_integration_split
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (h : ℕ) (s : ℝ) (l : JetLocalCoefficients)
    (I : JetKernel p) (ζ : ℂ) (κ ρ : ℝ)
    (hI : I.IsIrrelevant) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hd : JetSamplingKernel.Valid D (h + 1))
    (hIf : (I.normalize ζ).FiniteAt κ ρ (s / 2))
    (hSf : ((((jetKernelCanonicalIntegration g).selfPart h
      ((JetKernel.localize p s l).add I)).normalize ζ)).FiniteAt κ ρ (s / 2))
    (hBf : ((((jetKernelCanonicalIntegration g).branchingPart h
      ((JetKernel.localize p s l).add I)).normalize ζ)).FiniteAt κ ρ (s / 2)) :
    ((((jetKernelCanonicalIntegration g).integration h
      ((JetKernel.localize p s l).add I)).normalize ζ).trim D (h + 1)) =
      ((I.normalize ζ).add
        ((((jetKernelCanonicalIntegration g).selfPart h I).normalize ζ).trim D (h + 1))).add
          ((((jetKernelCanonicalIntegration g).branchingPart h
            ((JetKernel.localize p s l).add I)).normalize ζ).trim D (h + 1)) := by
  let G := jetKernelCanonicalIntegration g
  let L := JetKernel.localize p s l
  let V := L.add I
  let S := (G.selfPart h V).normalize ζ
  let B := (G.branchingPart h V).normalize ζ
  have hLf := JetKernel.normalize_localize_finiteAt p s l ζ κ ρ (s / 2)
  have hadd {K J : JetKernel p} (hK : K.FiniteAt κ ρ (s / 2))
      (hJ : J.FiniteAt κ ρ (s / 2)) : (K.add J).FiniteAt κ ρ (s / 2) :=
    (K.add_normAt_le J κ ρ (s / 2) (by positivity)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hK,hJ⟩)
  change ((((L.add I).add (G.selfPart h V)).add (G.branchingPart h V)).normalize ζ).trim
    D (h + 1) = _
  rw [JetKernel.normalize_add, JetKernel.normalize_add, JetKernel.normalize_add]
  rw [JetKernel.trim_add_of_finiteAt (hadd (hadd hLf hIf) hSf) hBf hκ hρ (by positivity) D (h + 1) hd,
    JetKernel.trim_add_of_finiteAt (hadd hLf hIf) hSf hκ hρ (by positivity) D (h + 1) hd,
    JetKernel.trim_add_of_finiteAt hLf hIf hκ hρ (by positivity) D (h + 1) hd,
    JetKernel.trim_normalize_localize, (hI.normalize ζ).trim_eq]
  have hzero : (JetKernel.zero p).add (I.normalize ζ) = I.normalize ζ := by
    apply JetKernel.ext_value
    funext n a x
    exact zero_add _
  rw [hzero]
  rw [jetCanonicalSelfPart_trim_add_local g h s l I ζ D (h + 1)]

end TiltedIsing.Impl.RG
