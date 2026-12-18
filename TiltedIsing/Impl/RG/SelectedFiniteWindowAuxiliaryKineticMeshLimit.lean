-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKinetic
import TiltedIsing.Impl.Reference.PositionOrdinaryCarryLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner

/-! # Undivided kinetic read on auxiliary cuts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Reading a fixed raw plane coefficient on increasingly fine auxiliary
meshes gives its signed planar Taylor slope in undivided fields. -/
theorem NativePositionTrim.rawKinetic_tendsto_planeContact
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    {f : ℕ} (hf : 0 < f) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (V : VM f 0) [IsFiniteMeasure V.variation] :
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let Δ := (packet7C3Parameters D).sqrtDisc
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Δ))⁻¹ : ℝ)
    let T (B : {B : ℝ // 0 < B}) := c/2*B.val
    let hT (B : {B : ℝ // 0 < B}) : Fact (0 < T B) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
    let l : Filter {B : ℝ // 0 < B} := comap Subtype.val atTop
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤ →
    Tendsto (fun B =>
      letI := hT B
      nativeKineticTestTwo c B.val (nativeSuccessorPairedJetWord c B.val (T B) a β dirs V)) l
      (𝓝 ((Δ : ℂ) * (Complex.I * nativePositionContactAmplitude trim
        nativePositionTrimGeometryP β 1 V (nativePositionKineticLabel true 1)))) := by
  intro c R Δ a T periodPos l hV
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT (B : {B : ℝ // 0 < B}) : 0 < T B :=
    mul_pos (packet7InitialRadius_half_pos D) B.property
  let period (B : {B : ℝ // 0 < B}) : {t : ℝ // 0 < t} := ⟨T B, hT B⟩
  have hPeriod : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  let A (B : {B : ℝ // 0 < B}) :=
    letI : Fact (0 < T B) := ⟨hT B⟩
    letI : Fact (0 < R*T B) := ⟨mul_pos hR (hT B)⟩
    (Δ : ℂ) * (Complex.I * nativePositionContactAmplitude trim
      (nativePositionTrimGeometryT (T B) R hR) β 1 V (nativePositionKineticLabel true 1))
  have hA : Tendsto A l (𝓝 _) :=
    ((nativePositionOrdinaryCarryContact_tendsto trim period hPeriod hR hκ.le V hV β 1
      (nativePositionKineticLabel true 1)).const_mul Complex.I).const_mul (Δ : ℂ)
  let K (B : {B : ℝ // 0 < B}) :=
    letI := periodPos B
    nativeKineticTestTwo c B.val (nativeSuccessorPairedJetWord c B.val (T B) a β dirs V)
  suffices h : Tendsto (fun B => K B - A B) l (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using h.add hA
  let M := ENNReal.ofReal ((Real.sqrt (R/2))^f * (R/2)^(ordinaryJetOrder dirs) / (R/2)^2) *
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation)
  let C := (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * M
  have hC : C ≠ ⊤ := by
    dsimp only [C, M]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV.ne)
  have hPrefactor : Tendsto (fun B => ENNReal.ofReal (Δ * (2 * Real.pi / (T B * (R/2)))))
      l (𝓝 0) := by
    have hTop : Tendsto (fun B => T B * (R/2)) l atTop :=
      hPeriod.atTop_mul_const (half_pos hR)
    have hz := ((tendsto_inv_atTop_zero.comp hTop).const_mul (2 * Real.pi)).const_mul Δ
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz
  have hUpper := ENNReal.Tendsto.mul_const (b := C) hPrefactor (Or.inr hC)
  rw [zero_mul] at hUpper
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  have hSize : ∀ᶠ B in l, (2 * Real.pi / c) * 2^j ≤ B.val := tendsto_comap.eventually_ge_atTop _
  have hFine : ∀ᶠ B in l, Real.pi / T B ≤ R/2/2 := by
    filter_upwards [hPeriod.eventually_ge_atTop (Real.pi / (R/2/2))] with B hB
    exact (div_le_iff₀ (hT B)).2 (by
      have h := (div_le_iff₀ (half_pos (half_pos hR))).1 hB
      simpa only [mul_comm] using h)
  filter_upwards [hSize, hFine] with B hB hFineB
  letI : Fact (0 < T B) := ⟨hT B⟩
  letI : Fact (0 < R*T B) := ⟨mul_pos hR (hT B)⟩
  letI : Fact (0 < (R/2)*T B) := ⟨mul_pos (half_pos hR) (hT B)⟩
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, hf⟩⟩
  have hc : 0 < c := by
    have h : 0 < c/2 := packet7InitialRadius_half_pos D
    linarith
  have hModes (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∃ hn : n ∈ irModes c B.val, irEquiv c B.val (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c B.val j := by
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      hc B.property j hB n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h 1⟩
  have hMass : (∫⁻ x, referenceUV_torusSteinerWeight (R*T B) κ (R • x) ∂V.variation) ≤
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation :=
    lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar _ _ hκ.le _
  have hMesh := trim.kinetic_sub_contact_enorm_le D B.property j R κ hR hκ hFineB hModes hf β V
    (hMass.trans_lt hV)
  have hJet : nativeJetMass (T B) κ 1 (R/2) R dirs V ≤ M := by
    simp only [nativeJetMass, M, one_pow, one_mul, add_zero]
    exact mul_le_mul' le_rfl hMass
  exact hMesh.trans (by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hJet))

end TiltedIsing.Impl.Reference.Packet7R1
