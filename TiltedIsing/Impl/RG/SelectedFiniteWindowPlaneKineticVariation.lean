-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticMeshLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKinetic

/-! # Continuity of the signed plane kinetic contact -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The signed undivided plane contact is Lipschitz in the raw weighted
variation. The four-mode estimate gives the constant before the plane
limit, with the same ordering and orientation on the two inputs. -/
theorem NativePositionTrim.planeKineticContact_enorm_sub_le_of_weightedVariation
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    {f : ℕ} (hf : 0 < f) (he : Even f) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (U V : VM f 0) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    let R := ((2 : ℝ)^j)⁻¹
    let Δ := (packet7C3Parameters D).sqrtDisc
    let mass (A : VM f 0) := ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂A.variation
    let read (A : VM f 0) := (Δ : ℂ) * (Complex.I * nativePositionContactAmplitude
      trim nativePositionTrimGeometryP β 1 A (nativePositionKineticLabel true 1))
    mass U < ⊤ → mass V < ⊤ →
    ‖read U - read V‖ₑ ≤
      ENNReal.ofReal Δ * (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2) * mass (U - V) := by
  intro R Δ mass read hU hV
  let c := packet7InitialRadius D
  let Side := {B : ℝ // 0 < B}
  let l : Filter Side := comap Subtype.val atTop
  let T (B : Side) := c/2 * B.val
  let hT (B : Side) : Fact (0 < T B) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  let a : ℂ := ((Real.sqrt ((c/2)^3 * Δ))⁻¹ : ℝ)
  let row (A : VM f 0) (B : Side) :=
    letI := hT B
    nativeKineticTestTwo c B.val (nativeSuccessorPairedJetWord c B.val (T B) a β dirs A)
  let : Nonempty (Slots f 0) := ⟨.inl ⟨0, hf⟩⟩
  let : IsFiniteMeasure (U - V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hLim : Tendsto (fun B => row U B - row V B) l (𝓝 (read U - read V)) :=
    (trim.rawKinetic_tendsto_planeContact D j κ hκ hf β U hU).sub
      (trim.rawKinetic_tendsto_planeContact D j κ hκ hf β V hV)
  have hDiff : mass (U - V) < ⊤ := by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hU,hV⟩
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hc : 0 < c := by
    have h : 0 < c/2 := packet7InitialRadius_half_pos D
    linarith
  have hSize : ∀ᶠ B in l, (2 * Real.pi / c) * 2^j ≤ B.val := tendsto_comap.eventually_ge_atTop _
  have hPeriod : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hFine : ∀ᶠ B in l, Real.pi / T B ≤ R/2/2 := by
    filter_upwards [hPeriod.eventually_ge_atTop (Real.pi / (R/2/2))] with B hB
    exact (div_le_iff₀ (hT B).out).2 (by
      have h := (div_le_iff₀ (half_pos (half_pos hR))).1 hB
      simpa only [mul_comm] using h)
  letI : l.NeBot := comap_neBot fun S hS => by
    obtain ⟨B, hB⟩ := mem_atTop_sets.mp hS
    exact ⟨⟨max B 1, zero_lt_one.trans_le (le_max_right _ _)⟩, hB _ (le_max_left _ _)⟩
  apply le_of_tendsto hLim.enorm
  filter_upwards [hSize,hFine] with B hB hFineB
  letI := hT B
  letI : Fact (0 < R*T B) := ⟨mul_pos hR (hT B).out⟩
  letI : Fact (0 < (R/2)*T B) := ⟨mul_pos (half_pos hR) (hT B).out⟩
  have hModes (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∃ hn : n ∈ irModes c B.val, irEquiv c B.val (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c B.val j := by
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      hc B.property j hB n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h 1⟩
  have hMass : (∫⁻ x, referenceUV_torusSteinerWeight (R*T B) κ (R • x) ∂(U-V).variation) ≤
      mass (U-V) :=
    lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar _ _ hκ.le _
  have h := trim.kinetic_enorm_le_of_rawMass D B.property j R κ hR hR₁ hκ
    hFineB hModes hf he β (U-V) (hMass.trans_lt hDiff)
  have hSub : row (U-V) B = row U B - row V B := by
    dsimp only [row]
    rw [pairedJetWord_sub_with_directions, map_sub]
  change ‖row (U-V) B‖ₑ ≤ _ at h
  rw [hSub] at h
  refine h.trans ?_
  simp only [nativeJetMass, one_pow, one_mul, add_zero, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMass))

end TiltedIsing.Impl.Reference.Packet7R1
