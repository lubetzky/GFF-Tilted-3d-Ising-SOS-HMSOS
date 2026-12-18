-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBareDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceFermiCutoff
import TiltedIsing.Impl.RG.RouteBReferenceFreePreparedSupport
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import TiltedIsing.Impl.Reference.FreeRun

/-! # Free singleton test of Route B's diagonal comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- With a quadratic marked input and no ordinary input, the positive
singleton read consists entirely of its direct carry. -/
theorem Item5PrimitivePrefix.bilinearRead_eq_sourceCarry_of_freeQuadratic
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ)
    (hz : (B.history 0).2 = 0) (e : CoefficientRgEdge) (i t : Fin 2)
    (hord : B.sourcePrepared j [] = 0)
    (hquad : ∀ n, n ≠ 2 → ∀ α x, B.sourcePrepared j [e] n α x = 0) :
    B.bilinearRead j e i t = B.sourceCarry j e i t := by
  rw [B.sourceCarry_eq_input_read j hz e i t, Item5PrimitivePrefix.bilinearRead]
  rw [item5_bilinearSymbol_zero, item5_bilinearSymbol_zero]
  apply tsum_congr
  intro x
  let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel t] l, JetMultiIndex.zero)
  let y : Fin 2 → Pt := fun l => x l + anchor e
  let U := B.sourcePrepared j
  have hbranch (r : ℕ) (d : JetKernelOneStepColorDatum (r+2))
      (owner : Fin ([e] : SourceWord).length → Fin (r+2)) :
      sourceRGRawColorContraction (B.paired j) (r+2) d
        (fun l => U (subword [e] owner l)) 2 a y = 0 := by
    let k : Fin (r+2) := if owner 0 = 0 then 1 else 0
    have hk : k ≠ owner 0 := by
      dsimp only [k]
      split_ifs with h
      · rw [h]
        intro h10
        have hv := congrArg Fin.val h10
        simp at hv
      · exact Ne.symm h
    have hnil : subword [e] owner k = [] := by
      simp [subword, List.ofFn_succ, hk.symm]
    rw [sourceRGRawColorContraction_eq_zero_of_slot _ _ _ k
      (fun α z => by simp only [hnil, U, hord, Pi.zero_apply])]
    rfl
  have hself (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction (B.paired j) 1 d.datum (fun _ => U [e]) 2 a y = 0 :=
    sourceRGRawColorContraction_self_eq_zero_of_quadratic (B.paired j) d (U [e])
      hquad (by decide) a y
  change orderedField (B.paired j) U [e] 2 a y = U [e] 2 a y
  simp only [orderedField, allocate, hself, hbranch, mul_zero, Finset.sum_const_zero,
    tsum_zero, add_zero]

/-- The native free diagonal is nonzero for a nonzero edge weight.
If the raw field cutoff rejects the Fermi point, the corresponding
sampled bilinear on the free prepared words has value zero. -/
theorem routeBTaylorSeed_free_diagonal_ne_of_fermiCutoff
    (A : AdaptedInfraredCutoffData) (b : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi) (e : CoefficientRgEdge) (i : Fin 2)
    (hp : ∀ (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) k,
      ∀ᵐ x ∂(V 2 1 (by decide) χ α k).variation, x (.inl 0) = 0) :
    let G := physicalNativeShellChart A
    let X := routeBTaylorSeed (packet8RouteBReferenceMixedRun A b 0 c V hfin)
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor G i)
    ‖G.shell.p i‖ ≤ Real.pi →
    jetCircularSamplingCutoff (jetEnlargedSamplingRadius G 0) (G.shell.p i) = 0 →
    X.toPrimitive.sourcePrepared 0 [] = 0 →
    (∀ n, n ≠ 2 → ∀ a x, X.toPrimitive.sourcePrepared 0 [e] n a x = 0) →
    c e.2 i ≠ 0 →
    X.toPrimitive.bilinearRead 0 e i i ≠
      c e.2 i * (nativeDivisor G 0 1 * packet7C3Density G 0 1 w) := by
  intro G X w hπ hcut hord hquad hc
  rw [X.toPrimitive.bilinearRead_eq_sourceCarry_of_freeQuadratic 0 (by rfl) e i i hord hquad,
    routeBTaylorSeed_sourceCarry_zero_of_fermiCutoff A b 0 c V hfin hb hbπ e i hp hπ hcut,
    nativeDivisor_zero_coupling]
  have hρ : packet7C3Density G 0 1 w = 1 := by
    exact packet7C3ComplexDensity_zero_coupling G w 1
  simpa only [hρ, mul_one, ne_comm] using hc

end TiltedIsing.Impl.RG.Packet3
