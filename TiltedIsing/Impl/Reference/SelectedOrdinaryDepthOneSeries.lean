-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneWords
import all TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneSupport
import all TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneCoordinates
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.SelectedOrdinaryLowModes
import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog
import Mathlib.Tactic

/-! # The full signed ordinary input series at depth one -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem tsum_preparedWords_eq
    {I : ℕ → Type} {K : ∀ n, I n → Type} [∀ n p, Fintype (K n p)]
    (d : ∀ n p, K n p → ℕ) (G : ∀ n p, K n p → ℂ) (B : ℤˣ → ℂ)
    (hzero : ∀ n p k, d n p k = 0 → G n p k = 0)
    (S : ℂ)
    (hOrder : HasSum (fun n => (∑' p, ∑ k, if Even (d n p k) then G n p k else 0) +
      if n = 0 then ∑ w, B w else 0) S) :
    let O := Σ n, Σ p, K n p
    let Keep := {o : O // 0 < d o.1 o.2.1 o.2.2 ∧ Even (d o.1 o.2.1 o.2.2)}
    let C : Keep ⊕ ℤˣ → ℂ := Sum.elim (fun o => G o.1.1 o.1.2.1 o.1.2.2) B
    Summable C → (∑' l, C l) = S := by
  classical
  intro O Keep C hC
  let F (o : O) := if 0 < d o.1 o.2.1 o.2.2 ∧ Even (d o.1 o.2.1 o.2.2) then
      G o.1 o.2.1 o.2.2 else 0
  have hKeep : Summable (fun o : Keep => C (.inl o)) := hC.comp_injective Sum.inl_injective
  have hSupport : Function.support F ⊆ {o | 0 < d o.1 o.2.1 o.2.2 ∧ Even (d o.1 o.2.1 o.2.2)} := by
    intro o ho
    by_contra hn
    exact ho (ite_eq_right hn)
  have hKeepSum : HasSum F (∑' o : Keep, C (.inl o)) :=
    (hasSum_subtype_iff_of_support_subset hSupport).mp
      (hKeep.hasSum.congr_fun fun o => ite_eq_left o.property)
  have hsplit : (∑' l, C l) = (∑' o : Keep, C (.inl o)) + ∑' w, B w :=
    hKeep.tsum_sum (hC.comp_injective Sum.inr_injective)
  rw [hsplit, ← hKeepSum.tsum_eq, tsum_fintype (f := B), hKeepSum.summable.tsum_sigma]
  let R n := ∑' p : I n, ∑ k, if Even (d n p k) then G n p k else 0
  have hR (n : ℕ) : (∑' o : Σ p : I n, K n p, F ⟨n,o⟩) = R n := by
    rw [(hKeepSum.summable.sigma_factor n).tsum_sigma]
    apply tsum_congr
    intro p
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro k _
    change (if 0 < d n p k ∧ Even (d n p k) then G n p k else 0) =
      (if Even (d n p k) then G n p k else 0)
    by_cases he : Even (d n p k)
    · by_cases hp : 0 < d n p k
      · simp only [he,hp,and_self,ite_true]
      · simp only [he,hp,false_and,ite_false,ite_true,hzero n p k (Nat.eq_zero_of_not_pos hp)]
    · simp only [he,and_false,ite_false]
  simp_rw [hR]
  have hS : HasSum (fun n : ℕ => if n = 0 then ∑ w, B w else 0) (∑ w, B w) :=
    hasSum_ite_eq 0 _
  have hAdd := hOrder.summable.sub hS.summable
  have hRS : Summable R := hAdd.congr fun n => add_sub_cancel_right (R n) _
  exact (hRS.hasSum.add hS).unique hOrder

/-- The actual first successor gives the ordinary input series required by the
centered receiving estimate at depth one. The summable envelope, individual
plane limits and reconstruction of the whole receiving mask refer to the same
prepared coefficients. -/
theorem selectedOrdinaryFirstInput_engineeringSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r : ℝ := 1/2
        ‖nativeStepRatio D g 1‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
        ∃ (I : Type) (f : I → ℕ) (_ : ∀ l, 0 < f l ∧ Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (_ : ∀ L l, IsFiniteMeasure (U L l).variation)
          (_ : ∀ l, IsFiniteMeasure (V l).variation)
          (E : I → ℝ≥0∞),
          (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
          (∑' l, E l) ≤ ENNReal.ofReal (C * ‖g‖) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
            letI : Fact (0 < t*L) := ⟨hT⟩
            letI : Fact (0 < r*(t*L)) := ⟨mul_pos (by norm_num [r]) hT⟩
            nativeReceivingVacuum D g L 0 ≠ 0 ∧
            (∀ l, ENNReal.ofReal (A^(f l) * (Real.sqrt r)^(f l) / r^2) *
              (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ
                (fun k => r • x k) ∂(U L l).variation) ≤ E l) ∧
            ∃ J : Alg (irDim c L),
              nativeReceivingLowModeProjection c L 1 J =
                nativeReceivingLowModeProjection c L 1 (nativeCenteredPositionInput D g L 1) ∧
              let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
              (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
              (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) := by
  classical
  obtain ⟨d,C,Ck,κo,κk,hd,hC,hCk,hκo,hκk,H⟩ := selectedOrdinaryFirstInput_wordEnvelope P A hA
  let κ := min κo κk
  let M := 4*C + 4*(Fintype.card ℤˣ : ℝ)*A^2*Ck
  refine ⟨d,M,κ,hd,by dsimp only [M]; positivity,lt_min hκo hκk,?_⟩
  intro i g hg D Q c t a r
  obtain ⟨f₀,β₀,ν,νplane,E₀,hz,hdiv,hKplane,hν,hνplane,hE₀,hL⟩ := H i g hg
  refine ⟨hz,hdiv,?_⟩
  let z := nativeStepRatio D g 1
  let μ (L : ℝ) (w : ℤˣ) := (-(1+z)⁻¹) •
    nativeCenteredC3KineticCoefficient Q t (t*L) 1 z a w
  let μplane (w : ℤˣ) := (-(1+z)⁻¹) • (volume.withDensityᵥ (shellInverseFourierInterpolation
    (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q))).map
      nativeCenteredKineticPositions
  let O := Σ n : ℕ, Σ p : (Fin (n+1) → NativeCenteredZeroIndex),
    ∀ l, Finset (Fin (nativeCenteredZeroDegree (p l)))
  let degree (o : O) := f₀ o.1 o.2.1 o.2.2
  let Keep := {o : O // 0 < degree o ∧ Even (degree o)}
  let I := Keep ⊕ ℤˣ
  let f : I → ℕ := Sum.elim (fun o => degree o.1) (fun _ => 2)
  let β : ∀ l : I, Fin (f l) → Bool × Bool
    | .inl o => β₀ o.1.1 o.1.2.1 o.1.2.2
    | .inr w => fun l : Fin 2 => (decide (w = 1), l = 0)
  let U (L : ℝ) : ∀ l : I, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ
    | .inl o => ν L o.1.1 o.1.2.1 o.1.2.2
    | .inr w => μ L w
  let V : ∀ l : I, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ
    | .inl o => νplane o.1.1 o.1.2.1 o.1.2.2
    | .inr w => μplane w
  let E : I → ℝ≥0∞ := Sum.elim (fun o => 4 * E₀ o.1.1 o.1.2.1 o.1.2.2)
    (fun _ => ENNReal.ofReal (4*A^2*Ck*‖g‖))
  have hf (l : I) : 0 < f l ∧ Even (f l) := by
    cases l with
    | inl o => exact o.property
    | inr w => change 0 < 2 ∧ Even 2; decide
  have hU (L : ℝ) (l : I) : IsFiniteMeasure (U L l).variation := by
    cases l with
    | inl o => exact hν L o.1.1 o.1.2.1 o.1.2.2
    | inr w =>
      change IsFiniteMeasure (μ L w).variation
      dsimp only [μ,nativeCenteredC3KineticCoefficient]
      rw [VectorMeasure.variation_smul]
      have := pinnedKineticCoefficient_finite 4 (t*L)
        (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q)
      infer_instance
  have hV (l : I) : IsFiniteMeasure (V l).variation := by
    cases l with
    | inl o => exact (hνplane o.1.1 o.1.2.1 o.1.2.2).1
    | inr w => exact (hKplane w).1
  have hLim (l : I) : Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0) := by
    cases l with
    | inl o => exact (hνplane o.1.1 o.1.2.1 o.1.2.2).2
    | inr w => exact (hKplane w).2.1
  have hTotal : (∑' l, E l) ≤ ENNReal.ofReal (M*‖g‖) := by
    have hsum : (∑' o : O, E₀ o.1 o.2.1 o.2.2) ≤ ENNReal.ofReal (C*‖g‖) := by
      unfold O
      rw [ENNReal.tsum_sigma']
      simp_rw [ENNReal.tsum_sigma', tsum_fintype]
      exact hE₀
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    change (∑' o : Keep, 4 * E₀ o.1.1 o.1.2.1 o.1.2.2) +
      (∑' _ : ℤˣ, ENNReal.ofReal (4*A^2*Ck*‖g‖)) ≤ _
    rw [ENNReal.tsum_mul_left, tsum_fintype (f := fun _ : ℤˣ => ENNReal.ofReal (4*A^2*Ck*‖g‖)), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (add_le_add (mul_le_mul' le_rfl
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hsum)) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [M]
    ring
  refine ⟨I,f,hf,β,U,V,hU,hV,E,hLim,hTotal,?_⟩
  · have ht : 0 < t := half_pos (packet7Radius_pos D)
    have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L :=
      (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
    filter_upwards [hL,hSide] with L hCoeff hs
    intro hT
    let : Fact (0 < t*L) := ⟨hT⟩
    let : Fact (0 < r*(t*L)) := ⟨mul_pos (by norm_num [r]) hT⟩
    obtain ⟨hvac,hK,hMass,hCoord⟩ := hCoeff hs
    have hBudget (l : I) : ENNReal.ofReal (A^(f l) * (Real.sqrt r)^(f l) / r^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ
          (fun k => r • x k) ∂(U L l).variation) ≤ E l := by
      cases l with
      | inl o =>
        exact (ordinaryFirstInput_halfScaleMass_le o.property.1 _ A κ κo
          (zero_le_one.trans hA) (le_min hκo.le hκk.le) (min_le_left _ _) _).trans
            (mul_le_mul' le_rfl (hMass o.1.1 o.1.2.1 o.1.2.2))
      | inr w =>
        refine (ordinaryFirstInput_halfScaleMass_le (by decide : 0 < 2) _ A κ κk
          (zero_le_one.trans hA) (le_min hκo.le hκk.le) (min_le_right _ _) _).trans ?_
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hK w).2)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg A), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
    refine ⟨hvac,hBudget,?_⟩
    let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
    have hvariation (l : I) : (U L l).variation Set.univ ≤ E l := by
      cases l with
      | inl o =>
        have : Nonempty (Fin (degree o.1) ⊕ Fin 0) := ⟨.inl ⟨0,o.property.1⟩⟩
        have hweight (x : (Fin (degree o.1) ⊕ Fin 0) → ℝ × ℝ) :=
          referenceUV_torusSteinerWeight_one_le (t*L) κo hκo.le x
        have hpower : 1 ≤ ENNReal.ofReal (A^degree o.1) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
        refine le_trans ?_ ((hMass o.1.1 o.1.2.1 o.1.2.2).trans ?_)
        · rw [← lintegral_one]
          exact (lintegral_mono hweight).trans (le_mul_of_one_le_left' hpower)
        · exact le_mul_of_one_le_left' (by norm_num)
      | inr w =>
        have hweight (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
          referenceUV_torusSteinerWeight_one_le (t*L) κk hκk.le x
        calc
          _ ≤ ENNReal.ofReal (Ck*‖g‖) := by
            rw [← lintegral_one]
            exact (lintegral_mono hweight).trans (hK w).2
          _ ≤ _ := by
            change ENNReal.ofReal (Ck*‖g‖) ≤ ENNReal.ofReal (4*A^2*Ck*‖g‖)
            apply ENNReal.ofReal_le_ofReal
            have hA₂ : 1 ≤ A^2 := one_le_pow₀ hA
            have hfactor : 1 ≤ 4*A^2 := by linarith
            calc
              Ck * ‖g‖ = 1 * (Ck * ‖g‖) := (one_mul _).symm
              _ ≤ (4*A^2) * (Ck * ‖g‖) := mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = 4*A^2*Ck*‖g‖ := by ring
    have habs (u : Finset (Fin (4*irDim c L))) : Summable (fun l => ‖(basis _).coord u (Y l)‖) := by
      obtain ⟨B,hB,H⟩ := nativeCenteredPairedWord_coord_le_variation c L (t*L) a u
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      refine ne_of_lt ((ENNReal.tsum_le_tsum (g := fun l => B * E l) fun l => ?_).trans_lt ?_)
      · let : IsFiniteMeasure (U L l).variation := hU L l
        exact (H (β l) (U L l)).trans (mul_le_mul' le_rfl (hvariation l))
      · rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top hB (hTotal.trans_lt ENNReal.ofReal_lt_top)
    let J : Alg (irDim c L) := ∑ u, (∑' l, (basis _).coord u (Y l)) • basis _ u
    have hJ (u : Finset (Fin (4*irDim c L))) :
        (basis _).coord u J = ∑' l, (basis _).coord u (Y l) := congrFun ((basis _).repr_sum_self _) u
    refine ⟨J,?_,habs,fun u => ?_⟩
    · as_aux_lemma =>
      let X := nativeCenteredPositionInput D g L 1
      let P₁ := nativeReceivingLowModeProjection c L 1
      change P₁ J = P₁ X
      apply (basis _).ext_elem_iff.mpr
      intro u
      rw [show P₁ = nativeReceivingLowModeProjection c L 1 from rfl, nativeReceivingLowModeProjection_eq]
      simp only [repr_torus]
      by_cases hmode : ∀ l ∈ u, blockMode l ∈ lowShellModes c L 1
      · rw [Finset.prod_eq_one (fun l hl => ite_eq_left (hmode l hl)), one_mul, one_mul]
        change (basis _).coord u J = (basis _).coord u X
        rw [hJ]
        by_cases hfield : u.Nonempty ∧ Even u.card ∧ ∀ l ∈ u, InPhiBlock l
        · have hproj (j : ℕ) (hsub : lowShellModes c L 1 ⊆ lowShellModes c L j)
              (Z : Alg (irDim c L)) :
              (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z := by
            rw [nativeReceivingLowModeProjection_eq]
            simp only [Module.Basis.coord_apply, repr_torus]
            rw [Finset.prod_eq_one (fun l hl => ite_eq_left (hsub (hmode l hl))), one_mul]
          have hzero := hproj 0 (lowShellModes_succ_subset c (packet7Radius_pos D) L 0)
          have hone := hproj 1 (fun _ hl => hl)
          have hRead := hCoord u hfield.1 hfield.2.2 hfield.2.1 hzero hone
          have hX := congrArg ((basis _).coord u) (nativeOrdinaryInput_lowModes_eq_localizedKinetic D g L 1)
          rw [hone,hone] at hX
          rw [← hX]
          let G n p k := (basis _).coord u
            (nativeCenteredPairedWord c L (t*L) a (β₀ n p k) (ν L n p k))
          let K (w : ℤˣ) := (basis _).coord u (Y (.inr w))
          have hgzero n p k (hn : f₀ n p k = 0) : G n p k = 0 := by
            have hne : f₀ n p k ≠ u.card := by rw [hn]; exact Nat.ne_of_lt hfield.1.card_pos
            simp only [G,nativeCenteredPairedWord_coord,dite_eq_right hne]
          let B : I → ℂ := Sum.elim (fun o => G o.1.1 o.1.2.1 o.1.2.2) K
          have hB : B = fun l => (basis _).coord u (Y l) := by
            funext l
            cases l <;> rfl
          have hs : Summable B := hB.symm ▸ (habs u).of_norm
          have hsum := tsum_preparedWords_eq f₀ G K hgzero _ hRead hs
          change (∑' l, B l) = _ at hsum
          rwa [hB] at hsum
        · have hzX : (basis _).coord u X = 0 := by
            by_cases hφ : ∀ l ∈ u, InPhiBlock l
            · exact coord_nativeCenteredPositionInput_one_eq_zero_of_not_positive_even D g L hvac u
                (fun h => hfield ⟨h.1,h.2,hφ⟩)
            · exact coord_nativeCenteredPositionInput_one_eq_zero_of_not_all_phi D g L u hφ
          rw [hzX]
          rw [tsum_congr (g := fun _ => 0) ?_,tsum_zero]
          intro l
          by_cases hφ : ∀ l ∈ u, InPhiBlock l
          · have hne : f l ≠ u.card := by
              intro he
              exact hfield ⟨Finset.card_pos.mp (he ▸ (hf l).1),he ▸ (hf l).2,hφ⟩
            simp only [Y,nativeCenteredPairedWord_coord,dite_eq_right hne]
          · exact coord_nativeCenteredPairedWord_eq_zero_of_not_all_phi _ _ _ _ _ _ u hφ
      · push Not at hmode
        obtain ⟨l,hl,hn⟩ := hmode
        have hprod : ∏ l ∈ u, (if blockMode l ∈ lowShellModes c L 1 then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hl (ite_eq_right hn)
        simp only [hprod,zero_mul]
    · rw [hJ]
      exact (habs u).of_norm.hasSum

end TiltedIsing.Impl.Reference.Packet7R1
