-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVStencilReserves
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortChartCaps
import Mathlib.Tactic

/-! # Uniform rooted mass of the short native UV marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

noncomputable section

/-- On the supplied member, sum the short selected-line and residual
marks over all orders, original torus tuples and compatible histories
containing one cell root. The envelope is uniform in the choice of
embedded regular representatives and the history-dependent short lifts. -/
theorem physicalT3_nativeUVShortRootMass_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo p : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hp : 0 < p) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
    ∃ μ B : ℝ, 0 < μ ∧ 0 < B ∧
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
    rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
    ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z → ∀ r : ℝ, r ≠ 0 →
    let Γ := rgPeriodLattice T.basis
    let input {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) :
      Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := fun v => .inl (u v)
    let I (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) := VacuumTorusTupleHistory (input u)
    let words {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) := physicalTorusOuterWords (input u)
    let regular {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) :=
      ∀ v, (rgTorusPatternSize (u v) : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)
    ∀ (ref : (k : ℕ) → (u : Fin (k+1) → RGTorusPattern T) → Fin (k+1) → RGPlanarPattern)
      (short : (k : ℕ) → (u : Fin (k+1) → RGTorusPattern T) → I k u → Prop)
      (x : (k : ℕ) → (u : Fin (k+1) → RGTorusPattern T) → I k u →
        Fin (Fintype.card (FirstTreeInputSlot (words u))) → HexCoord)
      (shift : (k : ℕ) → (u : Fin (k+1) → RGTorusPattern T) → I k u → Fin (k+1) → Γ),
    (∀ k u, regular u →
      ∀ v, torusFirstStepPlanarPatternProjection T (ref k u v) = some (u v)) →
    (∀ k u h, short k u h →
      ∀ l, let label := firstTreeInputSlotLabel (words u) l
        let owner := (firstTreeInputSlotEnum (words u) l).1
        (x k u h l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T label.1 ∧
          (x k u h l, decide (label.2 = 0)) ∈ rgPlanarPatternSupportFinset (ref k u owner)) →
    (∀ k u h, short k u h →
      let label := firstTreeInputSlotLabel (words u)
      let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.1.val
      let bs := firstTreeRoleBlackSlot role h.1.property
      let ws := firstTreeRoleWhiteSlot role h.1.property
      let pos l := x k u h l + (shift k u h (firstTreeInputSlotEnum (words u) l).1).val
      ∀ a b, momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates (pos (bs a)) - torusFirstStepModeCoordinates (pos (ws b)))) ≤
        vacuumTreeSystole T / 4) →
    ∀ root : HexCoord ⧸ Γ,
      (∑' a : Σ k, Σ u, I k u,
        if regular a.2.1 ∧ short a.1 a.2.1 a.2.2 ∧
          root ∈ witnessFirstStepVacuumCells ⟨a.1, input a.2.1⟩ then
          ENNReal.ofReal (physicalT3NativeUVShortChangeMass D β ξ hT G frame (P.O i z) (P.cut i)
            r ⟨input a.2.1, a.2.2⟩ (x a.1 a.2.1 a.2.2) (shift a.1 a.2.1 a.2.2)) else 0) ≤
        ENNReal.ofReal (B * Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4))) := by
  let η := p/32
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨cap, hcap, hStencil⟩ := physicalT3_nativeUVStencilReserves_on_member W hSupport hH hlo hη
  refine ⟨cap, hcap, ?_⟩
  intro s b P hs hPressure
  obtain ⟨M, μ, hM, hμ, hStencil⟩ := hStencil s b P hs
  let price := 4 * Real.exp 4
  let L₀ := price * (8*M)
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀,price]; positivity
  obtain ⟨η', v, d, a, _, hv, hd, _, _, hη', hbranch, L, Pmatch, hCaps⟩ :=
    vacuumRegularShortChartCaps_of_externalInputs F hexistence hparity
      (fun i : W.weights => i.val) hp hM.le hL₀ hPressure
  change η' = η at hη'
  subst η'
  let D₀ := ENNReal.ofReal d / (1 - 4 * (ENNReal.ofReal L₀ * ENNReal.ofReal d / ENNReal.ofReal v))
  have hden := tsub_pos_iff_lt.mpr (hbranch.trans_lt (by norm_num : (1 : ℝ≥0∞) / 4 < 1))
  have hDfin : D₀ ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (ne_of_gt hden)
  have hDpos : 0 < D₀ := ENNReal.div_pos (ENNReal.ofReal_pos.mpr hd).ne'
    (ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) tsub_le_self)
  let K := η⁻¹ + 2*(M*price)/η^2
  have hK : 0 < K := by dsimp [K,price]; positivity
  refine ⟨μ, K * (D₀ * 2).toReal, hμ, mul_pos hK (ENNReal.toReal_pos
    (ENNReal.mul_pos hDpos.ne' (by norm_num)).ne' (ENNReal.mul_ne_top hDfin (by norm_num))), ?_⟩
  filter_upwards [hCaps] with β hCaps
  intro D hβ
  obtain ⟨N₀,hCaps⟩ := hCaps hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ Q T hT hN hShape hScale i z G hy frame hf hz r hr
  cases frame with
  | mk family member discarded order J q scale hScale' =>
    change family = P.fast i at hf
    subst family
    change member = z at hz
    subst member
    intro Γ input I words regular ref short x shift hproj hx hNear root
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i, z, discarded, order, J, q, scale, hScale'⟩
    let O := P.O i z
    let cut := P.cut i
    obtain ⟨hSpec,hRest,hImage,hMass,hLine,U,V,hU,hV,hGram⟩ :=
      hStencil hShape hScale i z G hy S rfl rfl r hr
    obtain ⟨act,hRoot,hDet⟩ := hCaps ξ hξ Q hT hN i ∅ G.twist hy.1 hy.2.1 hy.2.2
    have hw : cut.cutoff.weights = i.val := by rw [show cut = P.cut i from rfl, P.cut_eq i]; rfl
    have hs₀ : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val ≤ P.d := by
      change firstStepFamilyMovingSupportConstant (P.fast i).source * s.val ≤ P.d
      rw [show firstStepFamilyMovingSupportConstant (P.fast i).source = support from P.support_eq i,
        P.d_eq]
    let sup (u : RGTorusPattern T) := torusFirstTreesInputSupport
      (F := (∅ : Finset (RGTorusEdgeOrbit T))) (.inl u)
    let activity (u : RGTorusPattern T) := act (.inl u)
    let mass y := firstIntegrationSpatialWeight μ y * ‖physicalVacuumNativeLatticeRow S.family S.member O 0 y‖
    let line y z' := ENNReal.ofReal price * (2 * vacuumShortSupportLine T mass y z')
    have hSymm y z' : line y z' = line z' y := by
      dsimp only [line, vacuumShortSupportLine]
      rw [add_comm]
    have hrLine y : (∑' z', line y z') ≤ ENNReal.ofReal L₀ := by
      unfold line
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLine y) bot_le) bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by dsimp [price]; positivity)]
      congr 1
      unfold L₀
      ring
    have hRooted y : firstTreePatternSeries sup activity line y ≤ D₀ := by
      apply firstTreePatternSeries_bound sup activity line v hv (ENNReal.ofReal L₀) (ENNReal.ofReal d)
        hrLine _ y
      intro z'
      let g (u : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
        if z' ∈ torusFirstTreesInputSupport u then act u * TiltedIsing.Impl.rootedTreeExpWeight
          (ENNReal.ofReal v) (torusFirstTreesInputSupport u) else 0
      refine (le_of_eq (tsum_congr fun p => ?_)).trans
        ((ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective g).trans (hRoot z'))
      have hSupport : z' ∈ torusFirstTreesInputSupport (Sum.inl p : TorusFirstTreesInput T ∅) ↔
          z' ∈ sup p := Iff.rfl
      by_cases h : z' ∈ sup p
      · simp only [if_pos h, g, if_pos (hSupport.mpr h), activity]
        rfl
      · simp only [if_neg h, g, if_neg (mt hSupport.mp h)]
    let rate := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) * K
    let row (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) (h : I k u) :=
      if regular u ∧ short k u h ∧ root ∈ witnessFirstStepVacuumCells ⟨k,input u⟩ then
        physicalT3NativeUVShortChangeMass D β ξ hT G S O cut r ⟨input u,h⟩ (x k u h) (shift k u h)
      else 0
    have hNorm (k : ℕ) (u : Fin (k+1) → RGTorusPattern T) (h : I k u) :
        ‖physicalT3NativeUVShortChangeMass D β ξ hT G S O cut r
          ⟨input u,h⟩ (x k u h) (shift k u h)‖ =
        physicalT3NativeUVShortChangeMass D β ξ hT G S O cut r
          ⟨input u,h⟩ (x k u h) (shift k u h) :=
      Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)
    let roots : Finset (QuotientHexVertex Γ) := {(root,false),(root,true)}
    have hTotal := vacuumRootedHistory_mass_le_of_tupleBounds sup roots activity line hSymm
      D₀ (ENNReal.ofReal rate) hRooted I (fun k u h => ((row k u h : ℝ) : ℂ)) (by
        as_aux_lemma =>
          intro k u
          have hInc : root ∈ witnessFirstStepVacuumCells ⟨k,input u⟩ ↔ ∃ v, ∃ a ∈ roots, a ∈ sup (u v) :=
            physicalT3_nativeUVRoot_mem_iff ⟨k,input u⟩ root
          by_cases hRootMem : root ∈ witnessFirstStepVacuumCells ⟨k,input u⟩
          · rw [ite_eq_left (hInc.mp hRootMem)]
            by_cases hReg : regular u
            · have hReference (v : Fin (k+1)) :=
                (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mp (hproj k u hReg v)
              choose hi hp using hReference
              let refInput (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (ref k u v)
              have hp' (v : Fin (k+1)) : (input u v).map id Subtype.val = (refInput v).project T (hi v) :=
                congrArg Sum.inl (hp v).symm
              have hSmall (v : Fin (k+1)) (R : RGPlanarPattern) (hR : refInput v = .inl R) :
                  (rgPlanarPatternSize R : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) := by
                have hs := torusFirstStep_projectPlanarPattern_size T (ref k u v) (hi v)
                rw [hp v] at hs
                simpa only [← Sum.inl.inj hR, ← hs] using hReg v
              have caps v := hDet (input u v) (refInput v) (hi v) (hp' v) (hSmall v)
              have hBound := physicalT3_nativeUVShortTupleActivity_of_stencilMass D β ξ Q hT G
                cut S O i.val P.d P.d_pos (P.angle i) rfl hs₀ (P.chart i z) (P.inside i)
                (P.cut_eq i) (P.sep i) r hr (input u) refInput hi hp' L (Pmatch i)
                hy.1 hy.2.1 hy.2.2 hη (sq_nonneg (η/4))
                (by rw [Real.sqrt_sq (div_nonneg hη.le (by norm_num))]) U V hU hV hGram hM.le hμ.le
              dsimp only at hBound
              have hm := hBound hSpec hRest hMass.1 hMass.2 (fun a b y z' hy hz' =>
                (hImage a b y z' hy hz').2) (short k u) (x k u) (shift k u) (hx k u) (hNear k u)
                (fun v tag => by rw [hw]; exact (caps v).1 tag)
              have hAct (v : Fin (k+1)) :
                  (∑ tag, ENNReal.ofReal (vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights
                    G.twist tag (input u v) /
                    ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L (Pmatch i) tag (refInput v) (hi v))
                      (torusEntropyPatches_actualBerezinPatchKernel T i.val G.twist)).det‖ *
                    (Real.exp (3*η*((vacuumPlanarInputPatch L (Pmatch i) tag (refInput v)).1 : ℝ)) *
                      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^
                        Fintype.card (vacuumPlanarInputPatch L (Pmatch i) tag (refInput v)).2.2.Residual))) ≤
                    activity (u v) := by
                rw [hw]
                simpa only [input, activity, Sum.isRight, Bool.false_eq_true, ite_false, one_mul]
                  using (caps v).2
              refine (le_of_eq ?_).trans (hm.trans ?_)
              · rw [ENNReal.ofReal_tsum_of_nonneg]
                · apply tsum_congr
                  intro h
                  by_cases hS : short k u h
                  · simp only [row, hReg, hS, hRootMem, and_self, ite_true, Complex.norm_real,
                      hNorm k u h]
                    rfl
                  · simp [row,hS,hReg]
                · intro h
                  split
                  all_goals first | exact le_rfl | exact tsum_nonneg fun _ => norm_nonneg _
                · exact Summable.of_finite
              · refine mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right ?_ _) bot_le
                unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
                apply Finset.sum_le_sum
                intro tree _
                apply mul_le_mul_of_nonneg_right _ bot_le
                exact Finset.prod_le_prod' fun v _ => hAct v
            · simp [row,hReg]
          · rw [ite_eq_right (mt hInc.mpr hRootMem)]
            have hn : root ∉ witnessFirstStepVacuumCells ⟨k,input u⟩ := hRootMem
            simp [row,hn])
    have hCard : roots.card = 2 := by simp [roots]
    rw [hCard, Nat.cast_ofNat, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hDfin (by norm_num)),
      ← ENNReal.ofReal_mul (by unfold rate; positivity)] at hTotal
    have hRate : rate * (D₀ * 2).toReal = (K * (D₀ * 2).toReal) *
        Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) := by unfold rate; ring
    rw [hRate] at hTotal
    refine (le_of_eq (tsum_congr fun a => ?_)).trans hTotal
    by_cases h : regular a.2.1 ∧ short a.1 a.2.1 a.2.2 ∧
        root ∈ witnessFirstStepVacuumCells ⟨a.1,input a.2.1⟩
    · simp only [row, if_pos h, Complex.norm_real, hNorm a.1 a.2.1 a.2.2]
      rfl
    · simp [row,h]

end

end TiltedIsing.Impl.RG.Packet3
