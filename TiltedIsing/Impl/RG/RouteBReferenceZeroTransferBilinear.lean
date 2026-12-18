-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferKernel
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsLocalization
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

/-! # The zero-transfer symbol on the bilinear receiving band -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A conserving two-field test is unchanged when the source anchor is
exchanged for the first field anchor. The signed source-position sum is
taken before the resulting kernel is tested. -/
theorem routeB_zeroTransferKernel_symbol_eq_bilinearSymbol_of_mass
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (J : JetKernel p) (e : Fin 3)
    (hU : PhysicalT2SourceCovariant p U) (α : Fin 2 → Fin 4)
    (q : Fin 2 → ℝ × ℝ) (hq : jetQuasiMomentum α q = 0)
    (hα : ∀ m : Fin 2 → JetMultiIndex, jetWordMomentum p (fun i => (α i,m i)) = 0)
    (hMass : ∀ m : Fin 2 → JetMultiIndex,
      Summable fun x => ‖bilinear (0,e) (U [(0,e)]) α m x‖)
    (hJ : ∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt),
      HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] 2 (fun i => (α i,m i)) x)
        (J.value 2 (fun i => (α i,m i)) x)) :
    J.symbol 1 α q = sourceBilinearSymbol α (bilinear (0,e) (U [(0,e)]) α) q := by
  have hAnchor : anchor (0,e) = 0 := item5SourceAt_anchor 0 e
  let C : (Fin 2 → Pt) ≃ Pt × Pt :=
    { toFun := fun x => (x 1 - x 0,-x 0)
      invFun := fun u => ![-u.2,u.1-u.2]
      left_inv := by
        intro x
        funext i
        fin_cases i <;> simp <;> abel
      right_inv := by
        intro u
        apply Prod.ext <;> simp }
  let E : Pt ≃ RGAnchoredPositionTuple 1 :=
    { toFun := fun t => ⟨![0,t], rfl⟩
      invFun := fun x => x.val 1
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        fin_cases i
        · exact x.property.symm
        · rfl }
  unfold JetKernel.symbol sourceBilinearSymbol
  apply Finset.sum_congr rfl
  intro m _
  let a (i : Fin 2) : JetLeg := (α i,m i)
  congr 1
  let F (x : Fin 2 → Pt) := bilinear (0,e) (U [(0,e)]) α m x * jetSymbolPhase α q x
  have hF : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_mul, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal, mul_one] using hMass m
  have hRow : HasSum (fun z : Pt × Pt =>
      U [(selectedPatchFourierCoord z.2,e)] 2 a ![0,z.1] *
        jetSymbolPhase α q ![0,z.1]) (∑' x, F x) := by
    refine (C.symm.hasSum_iff.mpr hF.hasSum).congr_fun fun z => ?_
    let t := z.2
    let y := C.symm z
    have hy : (fun i => y i+t) = ![0,z.1] := by
      funext i
      fin_cases i <;> simp [C, y, t]
    have hTranslate := hU t [(0,e)] 2 a y
    have hPhase := jetSymbolPhase_translate α q y t
    have hChar : renormalizedLatticeCharacter 0 t = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    have hFermi : jetWordMomentum p a = 0 := hα m
    simp only [hy, hFermi, hChar, mul_one, List.map_cons, List.map_nil, physicalT2ShiftEdge,
      zero_add] at hTranslate
    rw [hy, hq, hChar, mul_one] at hPhase
    change _ = F y
    simp only [F, bilinear, hAnchor, add_zero, ← hPhase]
    exact congrArg (· * jetSymbolPhase α q ![0,z.1]) hTranslate
  have hPinned := hRow.prod_fiberwise fun u => (hJ m ![0,u]).mul_right (jetSymbolPhase α q ![0,u])
  let T (y : RGAnchoredPositionTuple 1) := J.value 2 a y.val * jetSymbolPhase α q y.val
  have hT : HasSum (T ∘ E) (∑' x, F x) := hPinned
  exact (E.hasSum_iff.mp hT).tsum_eq

end TiltedIsing.Impl.RG.Packet3
