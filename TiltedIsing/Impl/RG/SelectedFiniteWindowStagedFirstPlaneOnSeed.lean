-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedQuartic
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedFirstPlaneTables
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticAtomPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.QuarticCommonDivisorReadout

/-! # First grouped step on the actual compensated plane seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The first grouped step on the signed compensated seed supplies both
receiving tables and their initial difference with a seed-dependent
linear budget. The same signed mesh and restored atoms fix the first
outgoing ratio and quartic. -/
theorem selectedStagedFirstPlaneTables_of_compensatedSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData) :
    ∃ κ₀ ρ₀ : ℝ, 0 < κ₀ ∧ 1 ≤ ρ₀ ∧
    ∀ κ κ' ρ A η : ℝ, 0 < κ → κ < κ' → κ' ≤ κ₀ → ρ₀ ≤ ρ → 0 ≤ A → 0 < η →
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let Δ : ℂ := (packet7C3Parameters w.D).sqrtDisc
        ∀ (v : ∀ p : SectorWord 0, VM p.1 0),
          let U := finiteWindowOrdinaryAsPlaneWords v
          let mass (j : ℕ) := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ
            (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1)
          let read (p : SelectedScalarInputWord) :=
            nativePositionContactAmplitude
              (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
                (nativePositionSourceDegree_le 0))
              nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v ⟨p.1.val,p.2,Fin.elim0⟩)
              (.inr nativePositionLocalQuarticColors)
          let q₀ := Δ^2 * ∑' p, read p
          let pure := stagedOrdinaryPrescribedSeed w.D q₀
          let atom (l : NativePositionLocalLabel 0) :=
            (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (z 0) (1+z 1) 0 U l p) -
              finiteWindowKineticContacts (z 1) 0 l
          let q₁ := Δ^2 * atom (.inr nativePositionLocalQuarticColors)
          FiniteWindowCompensatedPlaneSeedFibres w g v →
          (∀ p, p.1 = 0 → v p = 0) → mass 0 v ≤ ENNReal.ofReal (A*|g|) →
          ‖z 0‖ ≤ min η (1/201) ∧ ‖z 1‖ ≤ min η (1/201) ∧
          (∀ lab, Summable (finiteWindowGroupedPlaneOrdinaryContact w.D (z 0) (1+z 1) 0 U lab)) ∧
          Summable read ∧ ‖q₀‖ ≤ C*|g| ∧ ‖q₁‖ ≤ C*|g| ∧
          Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g 1 B))
            atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D (z 0) 0 U p)) ∧
          atom = nativePositionPrescribedQuarticContacts w.D q₁ 0 ∧
          ∃ v' pure' : ∀ p : SectorWord 0, VM p.1 0,
            StagedOrdinaryGroupedPlaneStep w.D (z 0) (1+z 1) 0 U atom v' ∧
            StagedOrdinaryGroupedPlaneStep w.D (z 0) (1+z 1) 0
              (finiteWindowOrdinaryAsPlaneWords pure) atom pure' ∧
            (∀ p, p.1 = 0 → v' p = 0 ∧ pure' p = 0) ∧
            mass 1 v' ≤ ENNReal.ofReal (C*|g|) ∧ mass 1 pure' ≤ ENNReal.ofReal (C*|g|) ∧
            mass 1 (v'-pure') ≤ ENNReal.ofReal (C*|g|) ∧
            ∀ p, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
              v' p = VectorMeasure.dirac 0 (v' p univ) ∧ v' p = pure' p := by
  classical
  obtain ⟨κS,ρS,hκS,hρS,HS⟩ := selectedStagedSeedContacts_cancellation_of_planeFibres P D₀
  obtain ⟨BM,ΓM,κM,K,_,hΓM,hκM,hK,HM⟩ := finiteWindowStagedPlaneCut_mass_le_of_incomingMass P
  obtain ⟨ΓF,κF,tF,hΓF,hκF,htF,HF⟩ := selectedStagedFirstPlaneTables_of_seed_and_atomPrice P
  obtain ⟨Z,dZ,hZ,hdZ,HZ⟩ := selectedStagedSeedRatio_le_linear P
  let κ₀ := min κS (min κM κF)
  let ρ₀ := max ρS (max (16*Real.sqrt ΓM) (16*Real.sqrt ΓF))
  refine ⟨κ₀,ρ₀,lt_min hκS (lt_min hκM hκF),hρS.trans (le_max_left ..),?_⟩
  intro κ κ' ρ A η hκ hκκ' hκ₀ hρ hA hη
  have hκ' := hκ.trans hκκ'
  have hρM : 16*Real.sqrt ΓM ≤ ρ := (le_max_left ..).trans ((le_max_right ..).trans hρ)
  have hρF : 16*Real.sqrt ΓF ≤ ρ := (le_max_right ..).trans ((le_max_right ..).trans hρ)
  have hρ' : 0 < ρ := zero_lt_one.trans_le (hρS.trans ((le_max_left ..).trans hρ))
  obtain ⟨dS,hdS,HS⟩ := HS κ κ' ρ A hκ hκκ' (hκ₀.trans (min_le_left ..))
    ((le_max_left ..).trans hρ) hA
  obtain ⟨CF,hCF,HF⟩ := HF κ' ρ hκ' (hκ₀.trans ((min_le_right ..).trans (min_le_right ..))) hρF
  let T := ENNReal.ofReal (2 * (BM / ΓM))
  let a := ρ/2
  let X := 24*A
  let CM := 2+4*K*T
  let CL := 24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)
  let CQ := ENNReal.ofReal ((201/200 : ℝ)^2)*CL*CM
  let CB := ENNReal.ofReal ((2*(1+b*s.val))^2)
  let CO := CF + ENNReal.ofReal (ρ^4)*CQ
  let C := X*((2*CO + CB*CQ + CB*(24*ENNReal.ofReal ((ρ^4)⁻¹))).toReal)
  let η' := min η (1/201)
  let d₁ := min ((1+X+4*(T+tF).toReal*X)⁻¹) (η'/(1+Z+(CL*CM).toReal*X))
  have hT : T < ⊤ := ENNReal.ofReal_lt_top
  have hCB : CB < ⊤ := ENNReal.ofReal_lt_top
  have hSeedCoef : 24 * ENNReal.ofReal ((ρ^4)⁻¹) < ⊤ :=
    ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  have hCML : CM < ⊤ := ENNReal.add_lt_top.mpr
    ⟨by norm_num, ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hK) hT⟩
  have hCL : CL < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
  have hCQ : CQ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCL) hCML
  have hCO : CO < ⊤ := ENNReal.add_lt_top.mpr ⟨hCF,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCQ⟩
  have hCoef : 2*CO + CB*CQ + CB*(24*ENNReal.ofReal ((ρ^4)⁻¹)) < ⊤ := by
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hCO,ENNReal.mul_lt_top hCB hCQ⟩,
        ENNReal.mul_lt_top hCB hSeedCoef⟩
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hd₁ : 0 < d₁ := by
    dsimp only [d₁]
    exact lt_min (by positivity) (div_pos hη' (by positivity))
  refine ⟨C,min dS (min dZ d₁),by positivity,lt_min hdS (lt_min hdZ hd₁),?_⟩
  intro i g hg
  have hg₁ : |g| < d₁ := hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  filter_upwards [HS i g (hg.trans_le (min_le_left ..)),
    HZ i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))] with L hL hZL
  intro hLpos
  filter_upwards [hL hLpos,hZL hLpos] with M hSeed hz₀
  intro w z Δ v U mass read q₀ pure atom q₁ hFibre hZero hMass
  let x := ENNReal.ofReal (X*|g|)
  have hx : x < ⊤ := ENNReal.ofReal_lt_top
  have hSmall₁ : (1+X+4*(T+tF).toReal*X)*|g| ≤ 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1+X+4*(T+tF).toReal*X)).mp
      ((hg₁.trans_le (min_le_left ..)).trans_eq (one_div _).symm)
    exact (mul_comm _ _).trans_le h.le
  have hx₁ : x ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hSmall₁,abs_nonneg g, mul_nonneg (ENNReal.toReal_nonneg (a := T+tF)) hX]
  have hSmall : (T+tF)*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have ht : T+tF ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hT.ne,htF.ne⟩
    rw [← ENNReal.ofReal_toReal ht, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hSmall₁, mul_nonneg (show 0 ≤ 1+X by positivity) (abs_nonneg g)]
  have hSmall₂ : (1+Z+(CL*CM).toReal*X)*|g| ≤ η' := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1+Z+(CL*CM).toReal*X)).mp
      (hg₁.trans_le (min_le_right ..))
    exact (mul_comm _ _).trans_le h.le
  have hz0 : ‖z 0‖ ≤ η' :=
    hz₀.trans (by
      have hNonneg := mul_nonneg (mul_nonneg (ENNReal.toReal_nonneg (a := CL*CM)) hX) (abs_nonneg g)
      nlinarith only [hSmall₂,abs_nonneg g,hNonneg])
  have hzQuarter : ‖z 0‖ < 1/4 := hz0.trans_lt ((min_le_right ..).trans_lt (by norm_num))
  have hScale : stagedScale 0 = 1 := by simp [stagedScale]
  have hMass0 : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ ENNReal.ofReal (A*|g|) := by
    simpa only [mass,hScale] using hMass
  obtain ⟨hLimit,_,_,_,_,hAtom⟩ := hSeed v hzQuarter hFibre hZero hMass0
  have hv : mass 0 v ≤ x := hMass.trans (ENNReal.ofReal_le_ofReal (by
    dsimp only [X]; nlinarith only [mul_nonneg hA (abs_nonneg g)]))
  have hPure : mass 0 pure ≤ x := by
    rw [show x = 24 * ENNReal.ofReal (A*|g|) by
      dsimp only [x,X]; rw [mul_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]]
    simpa only [mass,hScale] using stagedOrdinaryPrescribedSeed_planeMass_le_of_seedRead
      w.D κ' ρ hκ' hρ' v _ ENNReal.ofReal_lt_top hMass0
  have hGram : ΓM ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓM)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
  have hCut := HM i (z 0) κ' a ρ 0 v x hκ'.le
    (hκ₀.trans ((min_le_right ..).trans (min_le_left ..))) hzQuarter (half_pos hρ') hρ'
    (by dsimp [a]; linarith) hGram (by dsimp [a]; linarith) hx
    ((mul_le_mul' le_self_add le_rfl).trans hSmall) hv
  have hQuad : K*T*(2*x)^2 ≤ (4*K*T)*x := by
    rw [show K*T*(2*x)^2 = (4*K*T)*(x*x) by ring]
    exact mul_le_mul' le_rfl ((mul_le_mul' hx₁ le_rfl).trans_eq (one_mul x))
  have hCut' := hCut.trans ((add_le_add le_rfl hQuad).trans_eq (add_mul _ _ _).symm)
  have hCutFin := hCut'.trans_lt (ENNReal.mul_lt_top hCML hx)
  have hRatio := (finiteWindowStagedRatio_enorm_le_of_pretrimMass_and_kineticLimit
    w g 0 κ' a hκ' (half_pos hρ') U hCutFin hLimit).trans
    (mul_le_mul' le_rfl hCut')
  have hz1 : ‖z 1‖ ≤ η' := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hCL.ne
      (ENNReal.mul_ne_top hCML.ne hx.ne)) hRatio
    have hReal : ‖z 1‖ ≤ (CL*CM).toReal * (X*|g|) := by
      simpa only [x,mul_assoc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hX (abs_nonneg g)),
        ← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] using h
    exact hReal.trans (by nlinarith only [hSmall₂, mul_nonneg (show 0 ≤ 1+Z by positivity) (abs_nonneg g)])
  have hzGuard : ‖z 1‖ ≤ 1/201 := hz1.trans (min_le_right ..)
  have hDiv := norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hzGuard)
  have hDivNZ : 1+z 1 ≠ 0 := by
    intro h
    have he : z 1 = -1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hzGuard
    norm_num at hzGuard
  obtain ⟨hq₁,ha⟩ := finiteWindowStagedQuarticAtomPrice_le_of_pretrimMass
    w g 0 κ' a ρ hκ' (half_pos hρ') U hCutFin hDiv hAtom
  have hDelta : ‖Δ‖ₑ^2 ≤ CB := by
    rw [← enorm_pow, ← ofReal_norm,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (packet7C3Parameters w.D).sqrtDisc_pos.le]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (packet7C3Parameters w.D).sqrtDisc_pos.le
      (packet7C3SelectedChart_sqrtDisc_le P i) _)
  obtain ⟨hsum,hq₀⟩ := finiteWindowStagedSeedQuartic_summable_and_enorm_le P i κ' ρ hκ' hρ'
    v x hx (by simpa only [mass,hScale] using hv)
  let y := ENNReal.ofReal (ρ^4)*CQ*x
  have hy : y < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCQ) hx
  have hAtomPrice : (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (stagedScale 0/2)
      (nativePositionLocalWordLabels.directions 0 l)) * ‖atom l‖ₑ) ≤ y := by
    let c := ENNReal.ofReal ((201/200 : ℝ)^2)
    exact (ha.trans (mul_le_mul' le_rfl hCut')).trans_eq (show
      (ENNReal.ofReal (ρ^4)*(c*CL))*(CM*x) = y by dsimp only [y,CQ,c]; ring)
  obtain ⟨v',pure',hv',hp',hZero',hV,hP,hDiff,hRelevant⟩ :=
    HF i (z 0) (z 1) v pure atom x y hzQuarter hDivNZ hDiv hx₁ hy
      ((mul_le_mul' le_add_self le_rfl).trans hSmall) hv hPure hAtomPrice
  have hLinear : ENNReal.ofReal (C*|g|) =
      (2*CO + CB*CQ + CB*(24*ENNReal.ofReal ((ρ^4)⁻¹)))*x := by
    let c := 2*CO + CB*CQ + CB*(24*ENNReal.ofReal ((ρ^4)⁻¹))
    change ENNReal.ofReal ((X*c.toReal)*|g|) = c*ENNReal.ofReal (X*|g|)
    rw [show (X*c.toReal)*|g| = c.toReal*(X*|g|) by ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCoef.ne]
  have hQ0 : ‖q₀‖ₑ ≤ ENNReal.ofReal (C*|g|) :=
    hq₀.trans (hLinear.symm ▸ mul_le_mul' le_add_self le_rfl)
  have hQ1 : ‖q₁‖ₑ ≤ ENNReal.ofReal (C*|g|) := by
    refine (hq₁.trans (mul_le_mul' (mul_le_mul' hDelta le_rfl) hCut')).trans ?_
    rw [hLinear]
    calc
      _ = (CB*CQ)*x := by
        change (CB*(ENNReal.ofReal ((201/200 : ℝ)^2)*CL))*(CM*x) = _
        dsimp only [CQ]
        ring
      _ ≤ _ := mul_le_mul' (le_add_self.trans le_self_add) le_rfl
  have hMass' : 2*(CF*x+y) ≤ ENNReal.ofReal (C*|g|) := by
    rw [hLinear,show 2*(CF*x+y) = (2*CO)*x by dsimp only [y,CO]; ring]
    exact mul_le_mul' (le_self_add.trans le_self_add) le_rfl
  have hMass'' : CF*x+y ≤ ENNReal.ofReal (C*|g|) :=
    ((le_self_add.trans_eq (two_mul _).symm) : CF*x+y ≤ 2*(CF*x+y)).trans hMass'
  refine ⟨hz0,hz1,finiteWindowGroupedPlaneOrdinaryContact_summable_of_pretrimMass
    w.D (z 0) (1+z 1) 0 κ' a hκ' (half_pos hρ') U hCutFin,hsum,?_,?_,hLimit,hAtom,
    v',pure',hv',hp',hZero',hV.trans hMass'',hP.trans hMass'',hDiff.trans hMass',hRelevant⟩
  · simpa only [← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ C*|g|)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ0
  · simpa only [← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ C*|g|)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
