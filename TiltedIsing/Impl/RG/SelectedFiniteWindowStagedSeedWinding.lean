-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapChecklist
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedPlaneWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFullSeedRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialCompensatedSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import TiltedIsing.Impl.Reference.SelectedCenteredKineticVolume
import all TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerPassages
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # Initial winding price after grouping the actual compensated seeds -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem compensatedSeed_periodVariation
    (w : Window) (g : ℝ) (z : ℂ) (p : AuxiliaryCompensatedWord) :
    let t := packet7InitialRadius w.D/2
    let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
      (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map (fun x => t • x)
    let V := auxiliaryCompensatedPlaneSeed w.D g z X
    Tendsto (fun J : ℝ => (auxiliaryCompensatedMeasure w g (t*J) z p - V p).variation univ)
      atTop (𝓝 0) := by
  intro t X V
  cases p with
  | inl p =>
    change Tendsto (fun _ : ℝ => (V (.inl p) - V (.inl p)).variation univ) atTop (𝓝 0)
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  | inr v =>
    let Q := packet7C3Parameters w.D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let b : ℂ := (-(1+z)⁻¹)*z
    let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 1 v q))).map
        nativeCenteredKineticPositions
    have ht : 0 < t := packet7InitialRadius_half_pos w.D
    have hT := (tendsto_id.const_mul_atTop ht)
    have h := (tendsto_nativeCenteredC3KineticCoefficient_variation Q t 0 1 a v).2.comp hT
    have h' := ENNReal.Tendsto.const_mul (a := ‖b‖ₑ) h (Or.inr enorm_ne_top)
    rw [mul_zero] at h'
    refine h'.congr fun J => ?_
    have hU : auxiliaryCompensatedMeasure w g (t*J) z (.inr v) =
        b • nativeCenteredC3KineticCoefficient Q t (t*J) 0 1 a v := by
      simp only [auxiliaryCompensatedMeasure, a, b, Q, t]
      rw [centeredC3KineticCoefficient_linear, smul_smul]
    rw [hU, show V (.inr v) = b • ν from rfl]
    let K := nativeCenteredC3KineticCoefficient Q t (t*J) 0 1 a v
    change ‖b‖ₑ * (K-ν).variation univ = (b • K-b • ν).variation univ
    rw [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply]
    rfl

/-- The aligned signed sums of the actual torus and lifted plane seed words
give the initial defect required by the staged cap. The plane seed also
has a linear budget at a stronger exponent. The fibre identities
identify the depth-zero entries of the tables used at later shells. -/
theorem selectedFiniteWindow_stagedOrdinaryFullSeedPair_withSpatialReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ' > 0, ∀ (ρ κmax : ℝ), 1 ≤ ρ → 0 < κmax →
    ∃ κ A B c d : ℝ, 0 < κ ∧ κ ≤ κmax ∧ κ < κ' ∧ 0 < A ∧ 0 < B ∧ 0 < c ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          let T := packet7InitialRadius w.D/2*L
          let z := zAt w g 0
          let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
            (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
              (fun x => (packet7InitialRadius w.D/2) • x)
          let V := auxiliaryCompensatedPlaneSeed w.D g z X
          let p := auxiliaryCompensatedSectorWord
          let read (q : SectorWord 0) (R : ∀ a, VM (auxiliaryCompensatedDegree a) 0)
              (E : Set (Pos q.1 0)) (a : p ⁻¹' {q}) :=
            (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
              (show p a.val = q from a.property)) (R a.val)) E
          ∃ (u v : ∀ q : SectorWord 0, VM q.1 0),
            (∀ q E, MeasurableSet E →
              HasSum (read q (auxiliaryCompensatedMeasure w g T z) E) (u q E)) ∧
            (∀ q E, MeasurableSet E → HasSum (read q V E) (v q E)) ∧
            (∀ q, q.1 = 0 → v q = 0) ∧
            nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ 1 1
              (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal (A * |g|) ∧
            StagedOrdinarySeedWinding w g κ ρ B c (fun _ => u) (fun _ => v) ∧
            (∀ p : SelectedScalarInputWord,
              IsFiniteMeasure (u ⟨p.1.val,p.2,Fin.elim0⟩).variation) ∧
            ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
              (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
                Fin.elim0 (u ⟨p.1.val,p.2,Fin.elim0⟩)))
              ((basis _).coord k (gmt20NativeShellInput (packet7C3Parameters w.D)
                (packet7InitialRadius w.D) w.L z (ordinary w g 0 w.L))) := by
  obtain ⟨κTor,hκTor,hTor⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass_withSpatialReserve P
  refine ⟨κTor,hκTor,?_⟩
  intro ρ κmax hρ hκmax
  obtain ⟨κWind,B,c,dWind,hκWind,hB,hc,hdWind,hSeed⟩ :=
    selectedFiniteWindow_compensatedSeed_planeMass_le_linear_winding P ρ (zero_lt_one.trans_le hρ)
  obtain ⟨C,dTor,hC,hdTor,hTor⟩ := hTor ρ hρ
  let κ := min κmax (min κWind (κTor/2))
  have hκ : 0 < κ := lt_min hκmax (lt_min hκWind (half_pos hκTor))
  have hκWind' : κ ≤ κWind := (min_le_right ..).trans (min_le_left ..)
  have hκTor' : κ < κTor :=
    (min_le_right ..).trans_lt ((min_le_right ..).trans_lt (half_lt_self hκTor))
  refine ⟨κ,C,B,c/Real.sqrt 2,min dWind dTor,hκ,min_le_left ..,hκTor',hC,hB,
    div_pos hc (by positivity),lt_min hdWind hdTor,?_⟩
  intro i g hg
  obtain ⟨E,hE,hTail⟩ := hTor i g (hg.trans_le (min_le_right ..))
  filter_upwards [hSeed i g (hg.trans_le (min_le_left ..)), hTail, eventually_ge_atTop (1 : ℝ)]
    with L hPrice hTail hLarge
  intro hL
  filter_upwards [hPrice hL, hTail hL] with N hPrice hTail
  intro w T z X V p read
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hL
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using hT⟩
  let U := auxiliaryCompensatedMeasure w g T z
  let dirs (a : AuxiliaryCompensatedWord) := selectedPlaneDirections ∘ (p a).2.1
  let mass := nativeJetFamilyMass (m := 0) auxiliaryCompensatedDegree T κ ρ 1 1 dirs
  have hPos (a : AuxiliaryCompensatedWord) : 0 < (p a).1 := by
    cases a <;> simp [p, auxiliaryCompensatedSectorWord, auxiliaryCompensatedDegree]
  have hWeight (a : AuxiliaryCompensatedWord) :
      referenceUV_torusSteinerWeight T κ ≤
        (referencePlanar_steinerWeight κWind : Pos (auxiliaryCompensatedDegree a) 0 → ℝ≥0∞) := by
    letI : Nonempty (Slots (auxiliaryCompensatedDegree a) 0) := ⟨.inl ⟨0,hPos a⟩⟩
    intro x
    exact (referencePlanar_torusSteinerWeight_le_planar T κ hκ.le x).trans
      (referencePlanar_steinerWeight_mono_parameter κWind κ hκWind' x)
  have hExp : -c * Real.sqrt (T/2) = -(c/Real.sqrt 2) * Real.sqrt T := by
    rw [Real.sqrt_div hT.le]
    ring
  have hDef : mass (U-V) ≤ ENNReal.ofReal (B * |g| * Real.exp (-(c/Real.sqrt 2)*Real.sqrt T)) := by
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans (hPrice.trans_eq (by rw [hExp]))
    simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul,
      Pi.sub_apply, U]
    exact mul_le_mul' le_rfl (lintegral_mono (hWeight a))
  have hTorusPrice (a : AuxiliaryCompensatedWord) :
      ENNReal.ofReal (ρ^auxiliaryCompensatedDegree a) *
        (∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂(U a).variation) ≤ E a := by
    letI : Nonempty (Slots (auxiliaryCompensatedDegree a) 0) := ⟨.inl ⟨0,hPos a⟩⟩
    exact (mul_le_mul' le_rfl (lintegral_mono
      (referenceTorus_torusSteinerWeight_mono T hκTor'.le))).trans (hTail.2 T a)
  have hPlaneMass : nativeJetPlaneFamilyMass auxiliaryCompensatedDegree κTor ρ 1 1 dirs V ≤
      ENNReal.ofReal (C*|g|) := by
    unfold nativeJetPlaneFamilyMass
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans hE
    let t := packet7InitialRadius w.D/2
    have ht : 0 < t := packet7InitialRadius_half_pos w.D
    let M := ENNReal.ofReal (ρ^auxiliaryCompensatedDegree a)
    have hM : M ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hρ) _)).ne'
    let : Nonempty (Slots (auxiliaryCompensatedDegree a) 0) := ⟨.inl ⟨0,hPos a⟩⟩
    have hLim := compensatedSeed_periodVariation w g z a
    have hPlane := planePrice_of_auxiliaryPeriod t κTor ht hκTor.le
      (fun J => auxiliaryCompensatedMeasure w g (t*J) z a) (V a) (E a/M) hLim
      (Eventually.of_forall fun J hJ => by
        let : Fact (0 < t*J) := ⟨mul_pos ht hJ⟩
        apply (ENNReal.le_div_iff_mul_le (Or.inl hM) (Or.inl ENNReal.ofReal_ne_top)).mpr
        rw [mul_comm]
        exact hTail.2 (t*J) a)
    simpa only [M, Real.sqrt_one, one_pow, one_mul, mul_one, div_one, one_smul, mul_comm] using
      (ENNReal.le_div_iff_mul_le (Or.inl hM) (Or.inl ENNReal.ofReal_ne_top)).mp hPlane
  obtain ⟨u,hMass,hu,hFull⟩ := finiteWindowFullSeedRows_with_fibres_of_compensatedPrice
    w hLarge g ρ κ hρ hκ.le E (ENNReal.ofReal (C*|g|)) ENNReal.ofReal_lt_top hE hTorusPrice
  have hFinite (q : SelectedScalarInputWord) :
      IsFiniteMeasure (u ⟨q.1.val,q.2,Fin.elim0⟩).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ.le (zero_lt_one.trans_le hρ)
      one_pos q.1.property.2 _ _ (((ENNReal.le_tsum
        (f := fun y : SectorWord 0 => nativeJetMass T κ ρ 1 1
          (selectedPlaneDirections ∘ y.2.1) (u y)) ⟨q.1.val,q.2,Fin.elim0⟩).trans hMass).trans_lt
          ENNReal.ofReal_lt_top)
  obtain ⟨v,hv,hvMass⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows (m := 0)
    κTor ρ 1 hκTor.le (zero_lt_one.trans_le hρ) one_pos p hPos dirs V (fun _ => rfl)
    (hPlaneMass.trans_lt ENNReal.ofReal_lt_top)
  have hZero (q : SectorWord 0) (hq : q.1 = 0) : v q = 0 := by
    ext F hF
    have : IsEmpty (p ⁻¹' {q}) := ⟨fun a => (hPos a.val).ne'
      ((congrArg Sigma.fst (show p a.val = q from a.property)).trans hq)⟩
    simpa only [tsum_empty, VectorMeasure.zero_apply] using (hv q F hF).tsum_eq.symm
  refine ⟨u,v,hu,hv,hZero,hvMass.trans hPlaneMass,?_,hFinite,hFull⟩
  have hGroup := finiteWindowPreparedFibreMass_sub_le_of_gradedRows (m := 0)
    T κ ρ 1 1 hκ.le (zero_lt_one.trans_le hρ) one_pos p hPos dirs U V (fun _ => rfl) u v hu hv
  simpa only [StagedOrdinarySeedWinding, stagedOrdinaryInputDefect, stagedScale, pow_zero, inv_one]
    using hGroup.trans hDef

/-- The signed seed winding and plane budget on the same ordered tables. -/
theorem selectedFiniteWindow_stagedOrdinarySeedPair
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ κ' A B c d : ℝ, 0 < κ ∧ κ < κ' ∧ 0 < A ∧ 0 < B ∧ 0 < c ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          let T := packet7InitialRadius w.D/2*L
          let z := zAt w g 0
          let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
            (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
              (fun x => (packet7InitialRadius w.D/2) • x)
          let V := auxiliaryCompensatedPlaneSeed w.D g z X
          let p := auxiliaryCompensatedSectorWord
          let read (q : SectorWord 0) (R : ∀ a, VM (auxiliaryCompensatedDegree a) 0)
              (E : Set (Pos q.1 0)) (a : p ⁻¹' {q}) :=
            (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
              (show p a.val = q from a.property)) (R a.val)) E
          ∃ (u v : ∀ q : SectorWord 0, VM q.1 0),
            (∀ q E, MeasurableSet E →
              HasSum (read q (auxiliaryCompensatedMeasure w g T z) E) (u q E)) ∧
            (∀ q E, MeasurableSet E → HasSum (read q V E) (v q E)) ∧
            (∀ q, q.1 = 0 → v q = 0) ∧
            nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ 1 1
              (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal (A * |g|) ∧
            StagedOrdinarySeedWinding w g κ ρ B c (fun _ => u) (fun _ => v) := by
  obtain ⟨κ',_,hSeed⟩ := selectedFiniteWindow_stagedOrdinaryFullSeedPair_withSpatialReserve P
  obtain ⟨κ,A,B,c,d,hκ,_,hReserve,hA,hB,hc,hd,H⟩ := hSeed ρ 1 hρ one_pos
  refine ⟨κ,κ',A,B,c,d,hκ,hReserve,hA,hB,hc,hd,?_⟩
  intro i g hg
  filter_upwards [H i g hg] with L hL
  intro hPos
  filter_upwards [hL hPos] with M h
  intro w T z X V p read
  obtain ⟨u,v,hu,hv,hZero,hMass,hWind,_,_⟩ := h
  exact ⟨u,v,hu,hv,hZero,hMass,hWind⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
