-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualReciprocalSwap

/-! # Carry the signed swap through the complete derivative sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

/-- The quadratic quotient symbol is skew on conserving momenta.
The derivative sum changes variables by swapping the two derivatives
along with their exterior slots. -/
theorem physicalT3_uvPlanarTaggedResidual_rowSymbol_swap_of_reciprocal
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → Raw)
    (J : JetKernel p) (hJ : K 0 = J.value)
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (a b : Fin 4) (χ η : AddChar (Pt ⧸ Γ) ℂ) :
    let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
    let r := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor b, η)
    let row (n : ℕ) (u : Fin (n+2) → JetLeg) (x : Fin (n+1) → Pt ⧸ Γ) :=
      ∑' t : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ l, finiteVolumeBBFGridRowPhase Γ τ (u l.succ).1 (t.1 l)) *
          physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 (n+2) u
            (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (x,t.1)))
    (∀ u : Fin 2 → JetLeg, Summable fun t : (Fin 1 → Pt) × OrderedFieldRoot =>
      ‖physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 u (Fin.cons 0 t.1)‖) →
    InfraredReciprocalMomentum
      (infraredSignedMomentum a (p (infraredLabelFlavor a) + q) +
       infraredSignedMomentum b (p (infraredLabelFlavor b) + r)) →
    finiteVolumeJetRowSymbol Γ row 0 ![b,a] ![r,q] =
      -finiteVolumeJetRowSymbol Γ row 0 ![a,b] ![q,r] := by
  intro q r row hSum hRec
  let e : (Fin 2 → JetMultiIndex) ≃ JetMultiIndex × JetMultiIndex :=
    (Fin.consEquiv (fun _ : Fin 2 => JetMultiIndex)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) _))
  let S (u v : Fin 4) (z : ℝ × ℝ) (c d : JetMultiIndex) :=
    ∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
      finiteVolumeJetChargeCharacter v z (t.1 0) *
        physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 ![(u,c),(v,d)] (Fin.cons 0 t.1)
  have hSym (u v : Fin 4) (ξ ζ : AddChar (Pt ⧸ Γ) ℂ) :
      let q := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor u, ξ)
      let r := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v, ζ)
      finiteVolumeJetRowSymbol Γ row 0 ![u,v] ![q,r] =
        ∑ c : JetMultiIndex × JetMultiIndex, S u v r c.1 c.2 *
          (jetLegMultiplier u c.1 q * jetLegMultiplier v c.2 r) := by
    intro q r
    have hq : (fun l : Fin 2 => finiteVolumeBBFGridMomentum Γ τ
      (infraredLabelFlavor ((![u,v] : Fin 2 → Fin 4) l),
        (![ξ,ζ] : Fin 2 → AddChar (Pt ⧸ Γ) ℂ) l)) = ![q,r] := by
      funext l
      fin_cases l <;> rfl
    have h := physicalT3_uvPlanarTaggedResidual_rowSymbol_eq_pinnedFourier_of_summable
      g K Γ τ hτ 0 ![u,v] ![ξ,ζ] (fun c => hSum (fun i => ((![u,v] : Fin 2 → Fin 4) i,c i)))
    dsimp only at h
    rw [hq] at h
    rw [h]
    apply Fintype.sum_equiv e
    intro c
    have hc : (fun i => ((![u,v] : Fin 2 → Fin 4) i, c i)) = ![(u,c 0),(v,c 1)] := by
      funext i
      fin_cases i <;> rfl
    have hqAt (i : Fin 2) := congrFun hq i
    simp only [hqAt, hc, jetWordMultiplier]
    change (∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
      (∏ l : Fin 1, finiteVolumeJetChargeCharacter ((![u,v] : Fin 2 → Fin 4) l.succ)
        ((![q,r] : Fin 2 → ℝ × ℝ) l.succ) (t.1 l)) *
        physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2
          ![(u,c 0),(v,c 1)] (Fin.cons 0 t.1)) *
      (∏ l : Fin 2, jetLegMultiplier ((![u,v] : Fin 2 → Fin 4) l) (c l)
        ((![q,r] : Fin 2 → ℝ × ℝ) l)) = _
    rw [Fin.prod_univ_two]
    simp only [Fin.prod_univ_one]
    rfl
  have hForward := hSym a b χ η
  have hReverse := hSym b a η χ
  dsimp only at hForward hReverse
  rw [hForward, hReverse, ← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.prodComm JetMultiIndex JetMultiIndex)
  intro c
  change S b a q c.1 c.2 * (jetLegMultiplier b c.1 r * jetLegMultiplier a c.2 q) =
    -(S a b r c.2 c.1 * (jetLegMultiplier a c.2 q * jetLegMultiplier b c.1 r))
  rw [show S b a q c.1 c.2 = -S a b r c.2 c.1 from
    physicalT3_uvPlanarTaggedResidual_swapFourier_of_reciprocal g K J hJ (a,c.2) (b,c.1) q r hRec]
  ring

end TiltedIsing.Impl.RG.Packet3
