-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVInitialVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetUniform
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTorusMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeChartCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeInputCaps
import Mathlib.Tactic

/-! # The native cutoff-zero vacuum series on the supplied member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

noncomputable section

/-- At cutoff zero, the native torus vacuum orders sum absolutely on the
supplied packet member. The estimate also controls the joint rooted mass with
the endpoint-size and shortest selected-line reserves before they are spent.
The free UV determinant is retained in the exact augmentation. -/
theorem physicalT3_nativeUVTorusSeries_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo p : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hp : 0 < p) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
    ∃ μ σ C : ℝ, 0 < μ ∧ 0 < σ ∧ 0 < C ∧
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
    rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) → 2 * H < (T.scale : ℝ) →
    ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z → ∀ r : ℝ, r ≠ 0 →
    let O := P.O i z
    let cut := P.cut i
    let cov := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let input {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) :
        Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := fun v => .inl (u v)
    let I (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) := VacuumTorusTupleHistory (input u)
    let weighted (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) (h : I k u) :=
      let words := physicalTorusOuterWords (input u)
      let label := firstTreeInputSlotLabel words
      let q t := rgBerezinCoordinateIndex T (label t).1
      let d t v := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
      let w t v := firstIntegrationSpatialWeight μ (d t v +
        (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d t v)).val)
      let ell := vacuumCoordinateLineWeight (firstTreeInputWordFamily words)
        (fun t => (label t).2 != 0) w h
      let size := ∏ v, Real.exp (σ * vacuumTorusInputSize (input u v))
      (↑(size * ell) : ℂ) * physicalTorusOuterHistoryRow D β ξ hT cut G.twist 0 cov 0 ∅ ⟨input u, h⟩
    let order := physicalTorusUVSiteLogOrder D β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
    let UV := physicalTorusCompensatedUVPolynomial D β ξ hT G frame O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    (∀ x : HexCoord ⧸ rgPeriodLattice T.basis,
      (∑' a : Σ k, Σ u, I k u,
        if x ∈ witnessFirstStepVacuumCells (T := T) ⟨a.1, input a.2.1⟩
        then ENNReal.ofReal ‖weighted a.1 a.2.1 a.2.2‖ else 0) ≤ ENNReal.ofReal C) ∧
    Summable (fun k => ‖order k‖) ∧
    grassmannScalarPart G.modes UV =
      (∏ a, physicalTorusUVJetFactor G frame O 0 a) * Complex.exp (∑' k, order k) ∧
    grassmannScalarPart G.modes UV ≠ 0 := by
  let η := p / 16
  let σ := p / 8
  have hη : 0 < η := div_pos hp (by norm_num)
  have hσ : 0 < σ := div_pos hp (by norm_num)
  obtain ⟨c₀, hc₀, hCov⟩ := physicalVacuumNativeTorus_inputs_of_supportBound hSupport hH hlo hη
  obtain ⟨c₁, hc₁, hJet⟩ := physicalT3_nativeUVJetGridError_uniform_on_member support H hSupport hH
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
  intro W s b P hs hpw
  obtain ⟨M, L, μ, hM, hL, hμ, hCov⟩ := hCov P.C s (hs.trans (min_le_left _ _))
  obtain ⟨_, _, hJet⟩ := hJet W s b P (hs.trans (min_le_right _ _))
  let G₀ := 32 * Real.exp 4 * L
  have hG₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
  obtain ⟨η', v, d, a, _, hv, hd, _, _, hη', hbranch, hRoot⟩ :=
    vacuumTorusNativeChartCaps_of_externalInputs F hexistence hparity hp hM.le hG₀ hσ.le le_rfl
  change η' = η at hη'
  subst η'
  let B := ENNReal.ofReal d / (1 - 4 * (ENNReal.ofReal G₀ * ENNReal.ofReal d / ENNReal.ofReal v))
  have hBfin : B ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ne_of_gt (tsub_pos_iff_lt.mpr (hbranch.trans_lt (by norm_num))))
  have hBpos : 0 < B := by
    apply ENNReal.div_pos
    · exact (ENNReal.ofReal_pos.mpr hd).ne'
    · exact ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) tsub_le_self
  have hCap : 0 < (B * 2).toReal :=
    ENNReal.toReal_pos (ENNReal.mul_pos hBpos.ne' (by norm_num)).ne'
      (ENNReal.mul_ne_top hBfin (by norm_num))
  refine ⟨μ, σ, (B*2).toReal, hμ, hσ, hCap, ?_⟩
  filter_upwards [hRoot] with β hRoot
  intro D hβ
  obtain ⟨N₀, hRoot⟩ := hRoot hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ Q T hT hN hShape hSize hSizeJet i z G hy frame hf hz r hr
  cases frame with
  | mk family member discarded order J q scale hScale =>
    change family = P.fast i at hf
    subst family
    change member = z at hz
    subst member
    intro O cut cov input I weighted logOrder UV
    let S : LastModeMovingCoordinates T G.twist :=
      ⟨P.fast i, z, discarded, order, J, q, scale, hScale⟩
    let J₀ : Finset (RGTorusEdgeOrbit T) := ∅
    obtain ⟨chart, hChart⟩ := hRoot ξ hξ Q hT hN i.val (hpw i) J₀
    have hSupp : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support := (P.support_eq i).le
    have hScale₀ : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val ≤ P.d := by
      change firstStepFamilyMovingSupportConstant (P.fast i).source * s.val ≤ P.d
      rw [show firstStepFamilyMovingSupportConstant (P.fast i).source = support from P.support_eq i, P.d_eq]
    have hbare : (sourceFastSetup (P.fast i) z).mu = kasteleynSymbol i.val :=
      funext (kasteleynBareDispersion_plane i.val)
    obtain ⟨⟨hSpec, hRest⟩, _, _, hLine, _⟩ := hCov G S O i.val P.d P.d_pos (P.angle i)
      (P.K i) rfl hbare hSupp rfl (P.chart i z) (P.covariance_eq i z) hScale₀ (P.inside i)
      cut (P.cut_eq i) (P.sep i) hShape hSize r hr 0
    obtain ⟨hDet, hActivity⟩ := hChart G.twist hy.1 hy.2.1 hy.2.2
    have hW : cut.cutoff.weights = i.val := by rw [show cut = P.cut i from rfl, P.cut_eq i]; rfl
    let sup (u : RGTorusPattern T) := torusFirstTreesInputSupport (F := J₀) (.inl u)
    let line x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T μ cov x y)
    let det (u : TorusFirstTreesInput T J₀) tag := ‖((chart u tag).patchMatrix i.val G.twist).det‖
    let cost (u : TorusFirstTreesInput T J₀) tag := Real.exp (η * ((chart u tag).n : ℝ)) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart u tag).selected.Residual)
    let coeff (u : TorusFirstTreesInput T J₀) tag := vacuumTorusEndpointSplitMass Q hT i.val G.twist tag u
    let act (u : RGTorusPattern T) := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize (.inl u : TorusFirstTreesInput T J₀))) *
      ∑ tag, ENNReal.ofReal (coeff (.inl u) tag / det (.inl u) tag * cost (.inl u) tag)
    have hsymm x y : line x y = line y x := by
      dsimp only [line, vacuumTorusSelectedSupportLine]
      rw [add_comm]
    have hRootAct (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
        (∑' u, if x ∈ sup u then act u * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (sup u) else 0) ≤ ENNReal.ofReal d := by
      let activity (u : TorusFirstTreesInput T J₀) := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize u)) *
        ∑ tag, ENNReal.ofReal ((if u.isRight then a else 1) * coeff u tag / det u tag * cost u tag)
      let f (u : TorusFirstTreesInput T J₀) :=
        if x ∈ torusFirstTreesInputSupport u then activity u *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport u) else 0
      refine (le_of_eq (tsum_congr fun u => ?_)).trans
        ((ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective f).trans (hActivity x))
      simp [f, activity, sup, act]
    have hRooted x : firstTreePatternSeries sup act line x ≤ B :=
      firstTreePatternSeries_bound sup act line v hv (ENNReal.ofReal G₀) (ENNReal.ofReal d)
        (hLine μ hμ.le le_rfl) (by
          intro y
          refine (le_of_eq (tsum_congr fun u => ?_)).trans (hRootAct y)
          by_cases hu : y ∈ sup u <;> simp [hu]) x
    have hWeighted (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) :
        (∑' h, ENNReal.ofReal ‖weighted k u h‖) ≤
          firstTreePatternTupleWeight sup act line u / ((k+1).factorial : ℝ≥0∞) := by
      have hBound := physicalT3_nativeUVTorusTupleMass_of_stencilMass Q hT G cut S O
        i.val P.d P.d_pos (P.angle i) rfl hScale₀ (P.chart i z) (P.inside i) (P.cut_eq i) (P.sep i)
        r hr (input u) μ σ (fun w => chart (input u w)) hy.1 hy.2.1 hy.2.2
        hη (sq_nonneg (η/4)) (by rw [Real.sqrt_sq (div_nonneg hη.le (by norm_num))]) hM.le
        hSpec hRest (by rw [hW]; exact fun w tag => hDet (input u w) tag)
      rw [hW] at hBound
      refine (le_of_eq (tsum_congr fun h => ?_)).trans hBound
      dsimp only [weighted]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
      refine mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) ?_
      unfold vacuumCoordinateLineWeight
      exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    refine ⟨?_, ?_⟩
    · intro x
      let root : Finset (QuotientHexVertex (rgPeriodLattice T.basis)) := {(x,false), (x,true)}
      let rooted (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) (h : I k u) :=
        if x ∈ witnessFirstStepVacuumCells (T := T) ⟨k, input u⟩ then weighted k u h else 0
      have hMass := vacuumRootedHistory_mass_le_of_tupleBounds sup root act line hsymm B 1 hRooted
        I rooted (by
          intro k u
          have hRoot := physicalT3_nativeUVRoot_mem_iff ⟨k, input u⟩ x
          by_cases hx : x ∈ witnessFirstStepVacuumCells (T := T) ⟨k, input u⟩
          · have hy : ∃ v, ∃ a ∈ root, a ∈ sup (u v) := hRoot.mp hx
            simpa only [rooted, ite_eq_left hx, ite_eq_left hy, one_mul] using hWeighted k u
          · have hy : ¬ ∃ v, ∃ a ∈ root, a ∈ sup (u v) := fun h => hx (hRoot.mpr h)
            rw [ite_eq_right hy]
            simp [rooted, hx])
      have hcard : root.card = 2 := by simp [root]
      rw [hcard, one_mul, Nat.cast_ofNat] at hMass
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hBfin (by norm_num))]
      refine (le_of_eq (tsum_congr fun i => ?_)).trans hMass
      by_cases hx : x ∈ witnessFirstStepVacuumCells (T := T) ⟨i.1, input i.2.1⟩ <;>
        simp [rooted, hx]
    · have hFactor := (hJet i z hShape hSizeJet G S rfl).1
      apply physicalT3_nativeUVVacuum_nonzero_on_member_of_rootedMass P i z D β hβ ξ hξ
        hT G S rfl rfl r hr act line hsymm B hBfin hRooted _ (fun j =>
          physicalTorusUVJetFactor_ne_zero_of_reserve G S O 0 j (hFactor j))
      intro k u
      refine (ENNReal.tsum_le_tsum fun h => ENNReal.ofReal_le_ofReal ?_).trans (hWeighted k u)
      dsimp only [weighted]
      rw [norm_mul, Complex.norm_real]
      apply le_mul_of_one_le_left (norm_nonneg _)
      have hSize : 1 ≤ ∏ v, Real.exp (σ * vacuumTorusInputSize (input u v)) :=
        Finset.one_le_prod₀ fun v _ => Real.one_le_exp (mul_nonneg hσ.le
          (by change 0 ≤ ((u v).val.card : ℝ); positivity))
      have hW : 1 ≤ vacuumCoordinateLineWeight
          (firstTreeInputWordFamily (physicalTorusOuterWords (input u)))
          (fun t => (firstTreeInputSlotLabel (physicalTorusOuterWords (input u)) t).2 != 0)
          (fun t v =>
            let q l := rgBerezinCoordinateIndex T (firstTreeInputSlotLabel (physicalTorusOuterWords (input u)) l).1
            let d := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
            firstIntegrationSpatialWeight μ (d +
              (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val)) h := by
        unfold vacuumCoordinateLineWeight
        exact Finset.one_le_prod₀ fun _ _ => Real.one_le_exp (mul_nonneg hμ.le (Real.sqrt_nonneg _))
      rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hSize) (zero_le_one.trans hW))]
      exact hSize.trans (le_mul_of_one_le_right (zero_le_one.trans hSize) hW)

end

end TiltedIsing.Impl.RG.Packet3
