-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryRowMass
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryCutTrim
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The one-mark successor rows as a signed fibre sum of the alternated action

The rows of `MarkedSuccessor.row` of receiving degree `f` give, through their signed setwise sums
(`finiteWindowUnarySuccessorPlaneSigned`) and the fibre mass, the alternated action of the
successor table, and this sum splits into the Taylor branches of the cuts and the Dirac rows. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The one-mark successor rows of receiving degree `f`. -/
abbrev UnaryRowsOfDegree (f : ℕ) := {r : MarkedSuccessor.Row // MarkedSuccessor.degree r = f}

/-- The receiving label of a row of degree `f`. -/
@[expose] noncomputable def unaryRowTag (f : ℕ) (r : UnaryRowsOfDegree f) : ReceiverLegs f :=
  cast (congrArg ReceiverLegs r.property) (MarkedSuccessor.word r.val).2

/-- The row of degree `f`, as a measure with `f` fields. -/
@[expose] noncomputable def unaryRowRow (G : NativePositionShellGeometry) (ζ : ℂ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (f : ℕ) (r : UnaryRowsOfDegree f) : VM f 1 :=
  cast (congrArg (VM · 1) r.property)
    (MarkedSuccessor.row G nativePositionTrimGeometryP ζ U col r.val)

theorem unaryRow_label_eq (col : Fin 1 → Fin 3) (f : ℕ) (r : MarkedSuccessor.Row)
    (h : MarkedSuccessor.degree r = f) (β : ReceiverLegs f) :
    MarkedSuccessor.label col r = ⟨f,β,col⟩ ↔ unaryRowTag f ⟨r,h⟩ = β := by
  subst f
  change (⟨MarkedSuccessor.degree r, (MarkedSuccessor.word r).2, col⟩ : SectorWord 1) =
    ⟨_,β,col⟩ ↔ (MarkedSuccessor.word r).2 = β
  refine ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2 |> fun h => congrArg Prod.fst h, ?_⟩
  intro h
  exact congrArg (fun b => (⟨MarkedSuccessor.degree r, b, col⟩ : SectorWord 1)) h

/-- The receiving fibre of the rows of degree `f`, as a fibre of the label map. -/
@[expose] noncomputable def unaryRowFibreEquiv (col : Fin 1 → Fin 3) (f : ℕ) (β : ReceiverLegs f) :
    {r : UnaryRowsOfDegree f // unaryRowTag f r = β} ≃
      (MarkedSuccessor.label col ⁻¹' {⟨f,β,col⟩}) where
  toFun r := ⟨r.val.val, (unaryRow_label_eq col f r.val.val r.val.property β).mpr r.property⟩
  invFun r :=
    let h : MarkedSuccessor.degree r.val = f :=
      congrArg Sigma.fst (show MarkedSuccessor.label col r.val = ⟨f,β,col⟩ from r.property)
    ⟨⟨r.val,h⟩,(unaryRow_label_eq col f r.val h β).mp r.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The signed rows of the one-mark successor sum to the alternated action of its table. -/
theorem unaryRows_hasSum (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (f : ℕ)
    (Yu : ∀ q : SectorWord 1, VM q.1 1) (Y' : SelectedPlaneWords)
    (hY' : ∀ β : ReceiverLegs f, Y' f 1 β col = Yu ⟨f,β,col⟩)
    (hSigned : finiteWindowUnarySuccessorPlaneSigned D g j U col Yu)
    (hMass : ∀ q : SectorWord 1, (∑' i : (MarkedSuccessor.label col) ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord 1 => VM y.1 1) i.property)
        (MarkedSuccessor.row (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
          nativePositionTrimGeometryP (1 + nativeStepRatio D g (j+1)) U col i.val)).variation
        univ) < ⊤)
    (α : Fin f → Bool × Bool) (μ : Slots f 1 → Plane) :
    let G := nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)
    let ζ := 1 + nativeStepRatio D g (j+1)
    HasSum (fun r : UnaryRowsOfDegree f => receiverAlt α μ (fun γ q =>
      if γ = unaryRowTag f r then
        receiverLeaf D (unaryRowRow G ζ U col f r) (selectedPlaneDirections ∘ unaryRowTag f r) q
      else 0)) (receiverAction D Y' col α μ) := by
  intro G ζ
  have hSet (β : ReceiverLegs f) E (hE : MeasurableSet E) :
      HasSum (fun p : {r : UnaryRowsOfDegree f // unaryRowTag f r = β} =>
        unaryRowRow G ζ U col f p.val E) (Y' f 1 β col E) := by
    have h := (unaryRowFibreEquiv col f β).hasSum_iff.mpr (hSigned ⟨f,β,col⟩ E hE)
    rw [hY' β]
    refine h.congr_fun fun p => ?_
    rfl
  have hMass' (β : ReceiverLegs f) :
      (∑' p : {r : UnaryRowsOfDegree f // unaryRowTag f r = β},
        (unaryRowRow G ζ U col f p.val).variation univ) ≠ ⊤ := by
    have h := hMass ⟨f,β,col⟩
    rw [← (unaryRowFibreEquiv col f β).tsum_eq] at h
    refine ne_top_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
    rfl
  exact routeB_receiverAction_hasSum_of_signedCutFibres (I := UnaryRowsOfDegree f) D Y' col
    (unaryRowTag f) (unaryRowRow G ζ U col f) hMass' hSet α μ

/-- The rows of degree `f` are the Taylor branches of the cuts of degree `f` and the local labels
of degree `f`. -/
def unaryRowsEquiv (f : ℕ) : UnaryRowsOfDegree f ≃
    (Σ p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = f},
      (MarkedSuccessor.trim p.1).Branch) ⊕
      {l : NativePositionLocalLabel 1 // nativePositionLocalWordLabels.degree 1 l = f} where
  toFun r := match r with
    | ⟨.inl ⟨p,b⟩, h⟩ => .inl ⟨⟨p,h⟩, b⟩
    | ⟨.inr l, h⟩ => .inr ⟨l,h⟩
  invFun := Sum.elim (fun x => ⟨.inl ⟨x.1.1, x.2⟩, x.1.2⟩) (fun l => ⟨.inr l.1, l.2⟩)
  left_inv := by rintro ⟨⟨p,b⟩|l, h⟩ <;> rfl
  right_inv := by rintro (⟨⟨p,h⟩,b⟩|⟨l,h⟩) <;> rfl

/-- A sum over the rows of degree `f` splits into the sum over the Taylor branches of each cut of
degree `f` and the sum over the local labels of degree `f`. -/
theorem unaryRows_split {f : ℕ} (F : UnaryRowsOfDegree f → ℂ) {v : ℂ} (hF : HasSum F v) :
    ∃ a : ℂ, HasSum (fun p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = f} =>
        ∑ b : (MarkedSuccessor.trim p.1).Branch, F ⟨.inl ⟨p.1,b⟩, p.2⟩) a ∧
      v = a + ∑' l : {l : NativePositionLocalLabel 1 //
        nativePositionLocalWordLabels.degree 1 l = f}, F ⟨.inr l.1, l.2⟩ := by
  classical
  have h := (unaryRowsEquiv f).symm.hasSum_iff.mpr hF
  have hs := h.summable
  have h1 := (hs.comp_injective Sum.inl_injective).hasSum
  have h2 := (hs.comp_injective Sum.inr_injective).hasSum
  have hv := (h1.sum h2).unique h
  refine ⟨∑' b, ((F ∘ (unaryRowsEquiv f).symm) ∘ Sum.inl) b, ?_, hv.symm.trans ?_⟩
  · refine h1.sigma fun p => ?_
    exact hasSum_fintype _
  · rfl

open Classical in
/-- The remainder of a one-mark cut at its retained legs is the grouped cut remainder. -/
theorem unaryCut_remainder_eq (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (p : MarkedSuccessor.Cut)
    (α : Fin (MarkedSuccessor.cut p).degree → Bool × Bool)
    (μ : Slots (MarkedSuccessor.cut p).degree 1 → Plane) :
    receiverAlt α μ (fun γ q =>
      if γ = (routeBPhysicalCutLabel col (markedCutEquiv p)).2.1 then
        receiverLeaf D (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j
          (nativeStepRatio D g j)) U col p) (selectedPlaneDirections ∘ γ) q -
          receiverLocal D (selectedPlaneDirections ∘ γ) (MarkedSuccessor.raw
            (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col p) q
      else 0) = routeB_allocatedCutRemainder D g j U (markedCutEquiv p) col α μ := by
  have hβ := routeB_physicalCutLabel_eq_retainedLegs col (markedCutEquiv p)
  rw [markedRaw_eq_physicalRaw]
  unfold routeB_allocatedCutRemainder
  dsimp only
  congr 1
  funext γ k
  split_ifs with h1 h2 h2
  · subst h2
    rfl
  · exact absurd (h1.trans hβ) h2
  · exact absurd (h2.trans hβ.symm) h1
  · rfl

/-- The alternated read of one row of degree `f` at its receiving label. -/
@[expose] noncomputable def unaryRowRead (D : AdaptedInfraredCutoffData) (G : NativePositionShellGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (f : ℕ) (α : Fin f → Bool × Bool)
    (μ : Slots f 1 → Plane) (r : UnaryRowsOfDegree f) : ℂ :=
  receiverAlt α μ (fun γ q => if γ = unaryRowTag f r then
    receiverLeaf D (unaryRowRow G ζ U col f r) (selectedPlaneDirections ∘ unaryRowTag f r) q else 0)

open Classical in
/-- The Taylor branches of a cut of degree `f` contribute the outgoing divisor to the power
`f/2` times the grouped remainder of the cut. -/
theorem unaryRows_cut_branches (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) {f : ℕ} (p : MarkedSuccessor.Cut)
    (h : (MarkedSuccessor.cut p).degree = f)
    [IsFiniteMeasure (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j
      (nativeStepRatio D g j)) U col p).variation]
    (h₂ : ∀ a b, Integrable (fun x : Pos (MarkedSuccessor.cut p).degree 1 => ‖x a - x b‖ ^ 2)
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j
        (nativeStepRatio D g j)) U col p).variation)
    (α : Fin f → Bool × Bool) (μ : Slots f 1 → Plane) (hμ : ∑ a, μ a = 0) :
    ∑ b : (MarkedSuccessor.trim p).Branch,
      unaryRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
        (1 + nativeStepRatio D g (j+1)) U col f α μ ⟨.inl ⟨p,b⟩, h⟩ =
    (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) * routeB_allocatedCutRemainder D g j U
      (markedCutEquiv p) col (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 1 → Plane) h.symm) μ) := by
  subst h
  have key (b : (MarkedSuccessor.trim p).Branch) :
      unaryRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
        (1 + nativeStepRatio D g (j+1)) U col _ α μ ⟨.inl ⟨p,b⟩, rfl⟩ =
      receiverAlt α μ (fun γ q => if γ = markedBranchTag p b then
        receiverLeaf D (markedBranchRow (nativePositionShellGeometryPAtRatio D j
          (nativeStepRatio D g j)) (1 + nativeStepRatio D g (j+1)) U col p b)
          (selectedPlaneDirections ∘ γ) q else 0) := by
    unfold unaryRowRead
    refine congrArg (receiverAlt α μ) (funext fun γ => funext fun q => ?_)
    split_ifs with h1 h2 h2
    · subst h1
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  have hBr := unaryCut_branches_alt D (nativePositionShellGeometryPAtRatio D j
    (nativeStepRatio D g j)) (1 + nativeStepRatio D g (j+1)) U col p h₂ α μ hμ
  rw [Finset.sum_congr rfl fun b _ => key b, hBr, unaryCut_remainder_eq D g j U col p α μ]
  rfl

theorem unaryRowTag_local (l : NativePositionLocalLabel 1) :
    unaryRowTag 2 ⟨.inr l, rfl⟩ = diracRowTag l := by
  change (MarkedSuccessor.word (.inr l)).2 = diracRowTag l
  funext k
  refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
  have hd : nativePositionLocalWordLabels.directions 1 l k = [] := rfl
  change List.count i (nativePositionLocalWordLabels.directions 1 l k) = _
  rw [hd]
  simp [diracRowTag, JetMultiIndex.zero]

open Classical in
/-- The Dirac rows contribute the signed sum of the summed restored contacts. -/
theorem unaryRows_local_sum (D : AdaptedInfraredCutoffData) (G : NativePositionShellGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool)
    (μ : Slots 2 1 → Plane) :
    ∑ l : NativePositionLocalLabel 1, unaryRowRead D G ζ U col 2 α μ ⟨.inr l, rfl⟩ =
      ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
        ∑' p, finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col (α ∘ σ) p := by
  rw [← diracRows_receiverAlt D (fun l => ∑' p,
    finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col l p) α μ]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold unaryRowRead
  rw [unaryRowTag_local]
  refine congrArg (receiverAlt α μ) (funext fun γ => funext fun q => ?_)
  split_ifs with h1
  · subst h1
    rfl
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
