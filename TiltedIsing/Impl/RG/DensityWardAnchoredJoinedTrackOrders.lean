-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedOrders
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthPlaneFamily
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The native graph reads of an ordinary word table and a joined word
table on the same finite window. -/
@[expose] def WardJoinedTrackWindowRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ) {I H : Type}
    (ord : I → NativeEarlierJoinWord 0) (joint : H → NativeEarlierJoinWord 2)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) : Prop :=
  let c := packet7InitialRadius D
  let w : Window := ⟨D,L,hL,0⟩
  let Q := nativeReceivingLowModeProjection c L j
  (∀ v, HasSum (fun a => (basis _).coord v (Q (earlierJoinEval w Fin.elim0 (ord a))))
    ((basis _).coord v (Q (p8Exponent D g L j)))) ∧
  ∀ n, parityMap _ (X n) = X n ∧
    ∀ v, HasSum (fun a => (basis _).coord v (Q (earlierJoinEval w (fun k => if k = 0 then -n else n)
      (joint a)))) ((basis _).coord v (Q (X n)))

/-- At a fixed shell, every terminal order uses the same ordinary table
and the same divided joint table. Each joined fibre remains finite when
paired with the tuple of ordinary labels. -/
theorem selectedWardAnchoredJoinedTrackOrders_of_wordTables
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κCap ρMin q : ℝ, 0 < κCap ∧ 0 < ρMin ∧ 0 < q ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κCap → ρMin ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {I H J : Type} {K : J → Type} [∀ a, Fintype (K a)] (e : (Σ a, K a) ≃ H)
        (ord : I → NativeEarlierJoinWord 0) (joint : H → NativeEarlierJoinWord 2)
        (O : Side → ∀ a, VM (ord a).degree 0) (U : Side → ∀ a, VM (joint a).degree 2)
        (E : I → ℝ≥0∞) (B : J → ℝ≥0∞),
      (∑' a, E a) < ⊤ → (∑' a, B a) < ⊤ →
      ENNReal.ofReal ((4 : ℝ)⁻¹ * q) * (∑' a, E a) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(ord a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (O L a - (ord a).measure)) l (𝓝 0)) →
      (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(joint a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (U L a - (joint a).measure)) l (𝓝 0)) →
      let mass (L : Side) {m : ℕ} (w : NativeEarlierJoinWord m) :=
        let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R w.dirs w.measure
      (∀ᶠ L in l, (∀ a, mass L {ord a with measure := O L a} ≤ E a) ∧
        ∀ a, (∑ k, mass L {joint (e ⟨a,k⟩) with measure := U L (e ⟨a,k⟩)}) ≤ B a) →
      ∀ X : (L : Side) → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L.val),
      (∀ᶠ (L : Side) in l, WardJoinedTrackWindowRead D g L.val L.property j
        (fun a => {ord a with measure := O L a}) (fun a => {joint a with measure := U L a}) (X L)) →
      ∃ (μ : Side → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
        (A : ℕ → ℝ≥0∞), (∑' r, A r) ≠ ⊤ ∧
        (∀ L r, (μ L r).variation univ ≤ A r) ∧
        (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) l (𝓝 0)) ∧
        ∀ᶠ L in l, ∀ n r,
          let p := packet7C3WardPeriodicMode (T L) n
          p8IndexedFourierChildReadout (μ L r) (Sum.elim Fin.elim0 fun k => if k = 0 then -p else p) =
          ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j)
            r (Fin.lastCases (X L n) (fun _ : Fin r => p8Exponent D g L.val j)) scalarPart := by
  classical
  obtain ⟨κCap, ρMin, q, hκCap, hρMin, hq, hOrders⟩ := selectedWardAnchoredJoinedOrders_of_wordFibres P
  refine ⟨κCap,ρMin,q,hκCap,hρMin,hq,?_⟩
  intro i g j D c Side l T R hR κ ρ hκ hCap hρ hz I H J K hK e ord joint O U E B he hB
    hSmall hOrd hJoint mass hDom X hRead
  let good (L : Side) :=
    (∀ a, mass L {ord a with measure := O L a} ≤ E a) ∧
    ∀ a, (∑ k, mass L {joint (e ⟨a,k⟩) with measure := U L (e ⟨a,k⟩)}) ≤ B a
  let O' (L : Side) (a : I) : VM (ord a).degree 0 := if good L then O L a else 0
  let U' (L : Side) (a : H) : VM (joint a).degree 2 := if good L then U L a else 0
  have hρpos := hρMin.trans_le hρ
  have hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hOrdFin (L : Side) (a : I) : IsFiniteMeasure (O' L a).variation := by
    by_cases hL : good L
    · rw [show O' L a = O L a from if_pos hL]
      let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
      exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ hρpos hR
        (ord a).positive (ord a).dirs (O L a) ((hL.1 a).trans_lt ((ENNReal.le_tsum a).trans_lt he))
    · rw [show O' L a = 0 from if_neg hL, VectorMeasure.variation_zero]
      infer_instance
  have hJointFin (L : Side) (a : H) : IsFiniteMeasure (U' L a).variation := by
    by_cases hL : good L
    · rw [show U' L a = U L a from if_pos hL]
      let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
      let z := e.symm a
      have hz' : e ⟨z.1,z.2⟩ = a := e.apply_symm_apply a
      have hMass := (Finset.single_le_sum (f := fun k =>
        mass L {joint (e ⟨z.1,k⟩) with measure := U L (e ⟨z.1,k⟩)})
        (fun _ _ => bot_le) (Finset.mem_univ z.2)).trans (hL.2 z.1)
      rw [hz'] at hMass
      exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ hρpos hR
        (joint a).positive (joint a).dirs (U L a) (hMass.trans_lt ((ENNReal.le_tsum z.1).trans_lt hB))
    · rw [show U' L a = 0 from if_neg hL, VectorMeasure.variation_zero]
      infer_instance
  let Table := Σ m : ℕ, Σ Lb : Type, Σ Pm : Lb → NativeEarlierJoinWord m, Side → ∀ a, VM (Pm a).degree m
  let ordinary : Table := ⟨0,I,ord,O'⟩
  let joined : Table := ⟨2,H,joint,U'⟩
  let table (r : ℕ) (k : Fin (r+1)) : Table := if k = Fin.last r then joined else ordinary
  let src r k := (table r k).1
  let idx r k := (table r k).2.1
  let v r k := (table r k).2.2.1
  let u L r k := (table r k).2.2.2 L
  have hs (r : ℕ) (k : Fin (r+1)) : Fin.lastCases 2 (fun _ => 0) k = src r k := by
    induction k using Fin.lastCases with
    | last => simp only [src, table, eq_self, ite_true, Fin.lastCases_last, joined]
    | cast k => simp only [src, table, Fin.castSucc_ne_last, ite_false, Fin.lastCases_castSucc, ordinary]
  let keep (r : ℕ) : Fin 2 ≃ Σ k, Fin (src r k) :=
    (wardJoinedTerminalSlots r).trans (Equiv.sigmaCongrRight fun k => finCongr (hs r k))
  have hTableLast (r : ℕ) : table r (Fin.last r) = joined := if_pos rfl
  have hTableCast (r : ℕ) (k : Fin r) : table r k.castSucc = ordinary := if_neg (Fin.castSucc_ne_last k)
  let emb (r : ℕ) (k : Fin r) : idx r k.castSucc ≃ I :=
    Equiv.cast (congrArg (fun p : Table => p.2.1) (hTableCast r k))
  let e' (r : ℕ) : (Σ a, K a) ≃ idx r (Fin.last r) :=
    e.trans (Equiv.cast (congrArg (fun p : Table => p.2.1) (hTableLast r)).symm)
  let E' (r : ℕ) (k : Fin r) : idx r k.castSucc → ℝ≥0∞ := E ∘ emb r k
  let Valid (data : Table) : Prop :=
    (∀ L a, IsFiniteMeasure (data.2.2.2 L a).variation) ∧
    ∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(data.2.2.1 a).measure.variation) < ⊤ ∧
      Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L
        (data.2.2.2 L a - (data.2.2.1 a).measure)) l (𝓝 0)
  have hValidOrd : Valid ordinary :=
    ⟨hOrdFin, fun a => ⟨(hOrd a).1,(hOrd a).2.congr'
      (hDom.mono (fun L hL => by
        change earlierJoinBirthTorusMoment D κ R hR L (O L a - (ord a).measure) =
          earlierJoinBirthTorusMoment D κ R hR L (O' L a - (ord a).measure)
        rw [show O' L a = O L a from if_pos hL]))⟩⟩
  have hValidJoint : Valid joined :=
    ⟨hJointFin, fun a => ⟨(hJoint a).1,(hJoint a).2.congr'
      (hDom.mono (fun L hL => by
        change earlierJoinBirthTorusMoment D κ R hR L (U L a - (joint a).measure) =
          earlierJoinBirthTorusMoment D κ R hR L (U' L a - (joint a).measure)
        rw [show U' L a = U L a from if_pos hL]))⟩⟩
  have hValid (r : ℕ) (k : Fin (r+1)) : Valid (table r k) := by
    unfold table
    by_cases h : k = Fin.last r
    · rw [ite_eq_left h]
      exact hValidJoint
    · rw [ite_eq_right h]
      exact hValidOrd
  have hUFin (L : Side) (r : ℕ) (k : Fin (r+1)) (a : idx r k) :
      IsFiniteMeasure (u L r k a).variation := (hValid r k).1 L a
  have hData (r : ℕ) (k : Fin (r+1)) (a : idx r k) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(v r k a).measure.variation) < ⊤ ∧
      Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (u L r k a - (v r k a).measure)) l (𝓝 0) :=
    (hValid r k).2 a
  have hVFin (r : ℕ) (k : Fin (r+1)) (a : idx r k) : IsFiniteMeasure (v r k a).measure.variation := by
    let : Nonempty (Fin (v r k a).degree ⊕ Fin (src r k)) := ⟨.inl ⟨0,(v r k a).positive⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt (hData r k a).1
  have hCmp (r : ℕ) (k : Fin (r+1)) (a : idx r k) :
      Tendsto (fun L => mass L {v r k a with measure := u L r k a - (v r k a).measure}) l (𝓝 0) := by
    let C := ENNReal.ofReal (ρ^(v r k a).degree * (Real.sqrt R)^(v r k a).degree *
      R^(ordinaryJetOrder (v r k a).dirs + src r k) / R^2)
    simpa only [C, mass, nativeJetMass, earlierJoinBirthTorusMoment, mul_zero] using!
      ENNReal.Tendsto.const_mul (a := C) (hData r k a).2 (Or.inr ENNReal.ofReal_ne_top)
  let X' (L : Side) (n : ℤ × ℤ) (r : ℕ) : Fin (r+1) → Alg (irDim c L.val) :=
    Fin.lastCases (X L n) (fun _ : Fin r => p8Exponent D g L.val j)
  have hOrdDom (L : Side) (hL : good L) (p : Table) (hp : p = ordinary) :
      ∀ a : p.2.1, mass L {p.2.2.1 a with measure := p.2.2.2 L a} ≤
        E (Equiv.cast (congrArg (fun p : Table => p.2.1) hp) a) := by
    subst p
    intro a
    change mass L {ord a with measure := O' L a} ≤ E a
    rw [show O' L a = O L a from if_pos hL]
    exact hL.1 a
  have hJointDom (L : Side) (hL : good L) (p : Table) (hp : joined = p) (a : J) :
      let f (k : K a) : p.2.1 := Equiv.cast (congrArg (fun p : Table => p.2.1) hp) (e ⟨a,k⟩)
      (∑ k : K a, mass L {p.2.2.1 (f k) with measure := p.2.2.2 L (f k)}) ≤ B a := by
    subst p
    change (∑ k : K a, mass L {joint (e ⟨a,k⟩) with measure := U' L (e ⟨a,k⟩)}) ≤ B a
    simp only [U', if_pos hL]
    exact hL.2 a
  refine @hOrders i g j κ ρ hκ hCap hρ hz idx J K hK e' src keep
    (fun r k a => (v r k a).degree) (fun r k a => (v r k a).colors) (fun r k a => (v r k a).dirs)
    (fun r k a => (v r k a).dirs_length) (fun r k a => (v r k a).even) (fun r k a => (v r k a).positive)
    u (fun r k a => (v r k a).measure) hUFin hVFin (fun r k a => (hData r k a).1) hCmp
    E' B (∑' a, E a) hB.ne (fun r k => ?_) hSmall ?_ X' ?_
  · exact ((emb r k).tsum_eq E).le
  · filter_upwards [hDom] with L hL
    intro hRT
    exact ⟨fun r k => hOrdDom L hL (table r k.castSucc) (hTableCast r k),
      fun r a => hJointDom L hL (table r (Fin.last r)) (hTableLast r).symm a⟩
  · filter_upwards [hDom,hRead] with L hL hReadL n r
    unfold WardJoinedTrackWindowRead at hReadL
    refine ⟨?_,?_⟩
    · intro k
      induction k using Fin.lastCases with
      | last => simpa only [X',Fin.lastCases_last] using (hReadL.2 n).1
      | cast k => simpa only [X',Fin.lastCases_castSucc] using p8Exponent_even D g L.val j
    · let w : Window := ⟨D,L.val,L.property,0⟩
      let Q := nativeReceivingLowModeProjection c L.val j
      let SlotRead (p : Table) (q : Fin p.1 → ℤ × ℤ) (X : Alg (irDim c L.val)) := ∀ z,
        HasSum (fun a => (basis _).coord z (Q (finiteWindowTransferWord w
          (p.2.2.1 a).colors (p.2.2.1 a).dirs q (p.2.2.2 L a)))) ((basis _).coord z (Q X))
      have hLeft : SlotRead ordinary (fun _ => 0) (p8Exponent D g L.val j) := by
        have hz : (fun _ : Fin 0 => (0 : ℤ × ℤ)) = Fin.elim0 := funext fun a => a.elim0
        intro z
        refine (hReadL.1 z).congr_fun fun a => ?_
        change (basis _).coord z (Q (finiteWindowTransferWord w (ord a).colors (ord a).dirs
          (fun _ : Fin 0 => 0) (O' L a))) = (basis _).coord z (Q (earlierJoinEval w Fin.elim0
            {ord a with measure := O L a}))
        rw [show O' L a = O L a from if_pos hL, earlierJoinEval, hz]
      have hRight : SlotRead joined (fun z => if z.val = 0 then -n else n) (X L n) := by
        have hz (k : Fin 2) : k.val = 0 ↔ k = 0 := by
          constructor
          · exact fun hk => Fin.ext hk
          · intro hk
            rw [hk]
            rfl
        intro z
        change HasSum (fun a => (basis _).coord z (Q (finiteWindowTransferWord w
          (joint a).colors (joint a).dirs (fun z => if z.val = 0 then -n else n) (U' L a))))
          ((basis _).coord z (Q (X L n)))
        refine ((hReadL.2 n).2 z).congr_fun fun a => ?_
        rw [show U' L a = U L a from if_pos hL, earlierJoinEval]
        simp only [hz] <;> rfl
      intro k z
      induction k using Fin.lastCases with
      | last =>
        have hSlot (a : Fin (src r (Fin.last r))) :
            (keep r).symm ⟨Fin.last r,a⟩ = Fin.cast (by simp only [src,table, eq_self, ite_true,joined]) a := by
          apply (keep r).injective
          rw [Equiv.apply_symm_apply]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
        have hq : (fun a : Fin (src r (Fin.last r)) => if (keep r).symm ⟨Fin.last r,a⟩ = 0 then -n else n) =
            (fun a => if a.val = 0 then -n else n) := by
          funext a
          simp only [hSlot, Fin.ext_iff, Fin.val_cast, Fin.val_zero]
        have h' : SlotRead (table r (Fin.last r)) (fun z => if z.val = 0 then -n else n) (X L n) := by
          rw [hTableLast]
          exact hRight
        simpa only [SlotRead, X', Fin.lastCases_last, hq] using! h' z
      | cast k =>
        have hNoSlot : Fin (src r k.castSucc) → False := fun a => Fin.elim0 (Fin.cast (by simp only [src,table, Fin.castSucc_ne_last, ite_false,ordinary]) a)
        have hTransfer : (fun a : Fin (src r k.castSucc) =>
            if (keep r).symm ⟨k.castSucc,a⟩ = 0 then -n else n) =
            (fun _ => 0) := funext fun a => (hNoSlot a).elim
        have h' : SlotRead (table r k.castSucc) (fun _ => 0) (p8Exponent D g L.val j) := by
          rw [hTableCast]
          exact hLeft
        simpa only [SlotRead, X', Fin.lastCases_castSucc, hTransfer] using! h' z

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
