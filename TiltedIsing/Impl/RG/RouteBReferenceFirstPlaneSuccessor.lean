-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSuccessor
public import TiltedIsing.Impl.RG.RouteBReferenceJointUVReserve
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedActivity
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.C3WardUVKineticVolume

/-! # First plane successor from the pinned all-order Route B endpoint -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem packet9_seedSlice_mono_decay
    (B : SelectedPlaneWords) (M f n : ℕ) (A κ κ' : ℝ) (hκ : κ ≤ κ') :
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ A 1 0 B ⟨f,n,z⟩) ≤
      ∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity M κ' A 1 0 B ⟨f,n,z⟩ := by
  refine ENNReal.tsum_le_tsum fun z => ?_
  unfold boundedSourceInputActivity
  dsimp only
  split_ifs with h
  · let : Nonempty (Fin f ⊕ Fin n) := ⟨.inl ⟨0,h.2.1⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ' κ hκ _)
  · exact le_rfl

/-- At small real coupling on the selected compact charts, the first
 occurrence sum has finite weighted variation at every requested
source length. The coupling radius and spatial exponent are chosen
before the source-length bound. -/
theorem packet9RouteBReferenceFirstPlaneSuccessor_of_pinnedUV
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ),
        ‖g‖ < r →
        let D := packet7C3SelectedChart P i
        ∀ (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (M : ℕ),
        V.PinnedViaUV D →
        let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
        ∀ {f n : ℕ} (out : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3)
          (anchor : Fin f ⊕ Fin n), n ≤ M →
          ∃ T : VM f n, IsFiniteMeasure T.variation ∧
            (∫⁻ x, referencePlanar_steinerWeight κ x ∂T.variation) < ⊤ ∧
            ∀ E, HasSum (fun d : SelectedPlaneShape (m := n) out =>
              selectedPlaneOccurrenceRow d D g 0 B col anchor E) (T E) := by
  let K := Set.Icc (s.val / (4 * (1 + b * s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Set.Ioi 0 := fun _ hw =>
    (div_pos s.property (by positivity [P.hb.le,s.property])).trans_le hw.1
  let d := s.val^2
  have hd : 0 < d := pow_pos s.property _
  obtain ⟨rZ,CZ,hrZ,hCZ,hKinetic⟩ :=
    packet7C3WardUVRestart_kinetic_tendsto_on_compact K hK hpos d hd
  obtain ⟨C,κ₀,hC,hκ₀,hSucc⟩ := packet9RouteBReferencePlaneSuccessor_of_inputSlices P
  obtain ⟨κP,hκP,hP⟩ := packet9RouteBReferencePreparedSeed_positiveDegreeSum_le_of_pinnedUV K hK hpos
  obtain ⟨κO,hκO,hO⟩ := packet9RouteBReferencePreparedSeed_ordinary_le_of_pinnedUV K hK hpos
  let A := 1 + 32 * Real.sqrt (384 / Real.pi^2)
  have hA : 0 < A := by unfold A; positivity
  have hLarge : 32 * Real.sqrt (384 / Real.pi^2) ≤ A := by dsimp [A]; linarith
  obtain ⟨bP,hbP,γP,hγP,CP,hCP,hP⟩ := hP (2*A) (by positivity)
  obtain ⟨γO,hγO,CO,hCO,hO⟩ := hO (2*A) (by positivity)
  let L := CO / d + 8 * (2*A)^2 * CZ
  let κ := min κ₀ (min κP κO)
  let r := min rZ (min (d * min γP γO) (1 / (4 * (C+1) * (L+1))))
  have hL : 0 ≤ L := by unfold L; positivity
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hκP hκO)
  have hr : 0 < r := lt_min hrZ (lt_min (mul_pos hd (lt_min hγP hγO)) (by positivity))
  refine ⟨r,κ,hr,hκ,?_⟩
  intro i g hg D c V hfin M hPin B f n out col anchor hn
  have hw : packet7InitialRadius D / 2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hdisc : d ≤ (packet7C3Parameters D).discriminant :=
    packet7W4_selectedChart_discriminant_ge P i
  let u := ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖
  have hu : u ≤ ‖g‖ / d := by
    dsimp only [u]
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg
      (packet7C3Parameters D).discriminant_pos'.le]
    exact div_le_div_of_nonneg_left (norm_nonneg g) hd hdisc
  have hγ : u ≤ min γP γO :=
    hu.trans ((div_le_iff₀ hd).2 ((hg.le.trans
      ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (mul_comm _ _)))
  have hgr : (g : ℂ) ∈ Metric.ball (0 : ℂ) rZ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
    exact hg.trans_le (min_le_left _ _)
  obtain ⟨J,_,_,hJ⟩ := hKinetic D hw hdisc
  have hzBoth : ‖nativeStepRatio D g 0‖ ≤ CZ * ‖g‖ ∧ ‖nativeStepRatio D g 0‖ ≤ 1/2 := by
    rw [nativeStepRatio_zero_eq]
    simpa [packet7C3SelectedNativeRatios, gmt20NativePotential] using (hJ (g : ℂ) hgr).2
  obtain ⟨hzLin,hz⟩ := hzBoth
  have hBudget : ‖g‖ * (4 * (C+1) * (L+1)) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let O := CO * u + 8 * (2*A)^2 * ‖nativeStepRatio D g 0‖
  have hO₀ : 0 ≤ O := by unfold O u; positivity
  have hO₁ : O ≤ L * ‖g‖ := by
    calc
      _ ≤ CO * (‖g‖ / d) + 8 * (2*A)^2 * (CZ * ‖g‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hCO.le)
          (mul_le_mul_of_nonneg_left hzLin (by positivity))
      _ = _ := by unfold L; ring
  have hSmall : C * (2*O) < 1 := by
    calc
      _ ≤ (2 * C * L) * ‖g‖ := by nlinarith [mul_le_mul_of_nonneg_left hO₁ (show 0 ≤ 2*C by positivity)]
      _ ≤ ‖g‖ * (4 * (C+1) * (L+1)) := by
        rw [mul_comm _ ‖g‖]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg g)
        nlinarith [mul_nonneg hC.le hL]
      _ < 1 := hBudget
  let charge (t : Fin 3) (ω : Bool) :=
    ‖packet9ChiralityTransport D c t ω /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if ω then 1 else -1))‖
  let Q := ∑ t, ∑ ω, charge t ω
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCharge (t : Fin 3) (ω : Bool) : charge t ω ≤ Q := calc
    _ ≤ ∑ a, charge t a := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ω)
    _ ≤ Q := Finset.single_le_sum (f := fun t => ∑ ω, charge t ω)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ t)
  let U (k : ℕ) := if k = 0 then O else (3*Q/bP)^k * CP
  have hU (k : ℕ) : 0 ≤ U k := by
    unfold U
    split_ifs
    · exact hO₀
    · positivity
  have hSlices f' n' (_ : n' ≤ M) :
      (∑' z : (Fin f' → SelectedPlaneLeg) × (Fin n' → Fin 3),
        boundedSourceInputActivity M κ (2*A) 1 0 B ⟨f',n',z⟩) ≤ ENNReal.ofReal (U n') := by
    cases n' with
    | zero =>
      simp only [U, ite_true]
      exact (packet9_seedSlice_mono_decay B M f' 0 (2*A) κ κO
        ((min_le_right _ _).trans (min_le_right _ _))).trans
          ((ENNReal.le_tsum f').trans (hO D hw g c V hfin M hPin
            (hγ.trans (min_le_right _ _)) hz))
    | succ n' =>
      simp only [U, Nat.succ_ne_zero, ite_false]
      exact (packet9_seedSlice_mono_decay B M f' (n'+1) (2*A) κ κP
        ((min_le_right _ _).trans (min_le_left _ _))).trans
          ((ENNReal.le_tsum f').trans (hP D hw g c V hfin M hPin
            (hγ.trans (min_le_left _ _)) hz Q hQ hCharge (n'+1) (by omega)))
  obtain ⟨T,hT,hWeight,hSum⟩ := hSucc i (g : ℂ) 0 M κ A B hκ.le
    (min_le_left _ _) hA hLarge hz U hU (by simpa [U] using hSmall) hSlices out col anchor hn
  exact ⟨T,hT,by simpa using hWeight,hSum⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
