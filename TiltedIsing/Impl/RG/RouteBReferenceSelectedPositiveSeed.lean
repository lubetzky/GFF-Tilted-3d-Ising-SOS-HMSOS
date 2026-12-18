-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceJointUVReserve
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone

/-! # The compact UV reserve at the selected chart prices -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- Every positive source slice of the actual UV seed has finite activity on
the selected charts. The spatial reserve precedes the field price, and the
coupling radius is uniform over the chart points and all source lengths. -/
theorem packet9RouteB_selectedPositiveSeed_finiteActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ ρ > 0, ∃ d > 0,
      ∀ κ ≤ κ₀, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g 0‖ ≤ 1/2 →
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        ∀ M n : ℕ, 0 < n →
          (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ ρ 1 0
              (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin)) ⟨f,n,p⟩) < ⊤ := by
  let lo := s.val / (4 * (1 + b * s.val))
  let K := Set.Icc lo (1/2 : ℝ)
  have hlo : 0 < lo := by
    dsimp [lo]
    positivity [s.property, P.hb]
  have hK : K ⊆ Set.Ioi 0 := fun _ hz => hlo.trans_le hz.1
  obtain ⟨κ₀,hκ₀,H⟩ := packet9RouteBReferencePreparedSeed_positiveDegreeSum_le_of_pinnedUV
    K isCompact_Icc hK
  refine ⟨κ₀,hκ₀,?_⟩
  intro ρ hρ
  obtain ⟨a,ha,γ,hγ,C,hC,hSeed⟩ := H ρ hρ
  refine ⟨γ * s.val^2, mul_pos hγ (pow_pos s.property _),?_⟩
  intro κ hκ i g hg D hz F hfin c hPin M n hn
  have hDisc : s.val^2 ≤ (packet7C3Parameters D).discriminant := by
    rw [← (packet7C3Parameters D).sqrtDisc_sq]
    exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) _
  have hg' : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (packet7C3Parameters D).discriminant_pos'.le]
    apply (div_le_iff₀ (packet7C3Parameters D).discriminant_pos').mpr
    exact hg.le.trans (mul_le_mul_of_nonneg_left hDisc hγ.le)
  let q (t : Fin 3) (ω : Bool) := ‖packet9ChiralityTransport D c t ω /
    ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if ω then 1 else -1))‖
  let L := ∑ t : Fin 3, ∑ ω : Bool, q t ω
  have hL : 0 ≤ L := by dsimp [L,q]; positivity
  have hCharge (t : Fin 3) (ω : Bool) : q t ω ≤ L :=
    (Finset.single_le_sum (f := q t) (fun _ _ => norm_nonneg _) (Finset.mem_univ ω)).trans
      (Finset.single_le_sum (f := fun t => ∑ ω, q t ω)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ t))
  refine ((ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun p => ?_).trans
    (hSeed D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
      g c F hfin M hPin hg' hz L hL hCharge n hn)).trans_lt ENNReal.ofReal_lt_top
  let : Nonempty (Slots f n) := ⟨Sum.inr ⟨0,hn⟩⟩
  unfold boundedSourceInputActivity
  dsimp only
  split
  · exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ₀ κ hκ _)
  · exact le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
