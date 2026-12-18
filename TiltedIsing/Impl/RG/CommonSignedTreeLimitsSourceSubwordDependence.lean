-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredPrefix

/-! # The finite source recursion depends only on allocated subwords -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- An ordered allocation retains a sublist of the original word. This
keeps repeated occurrence positions distinct. -/
theorem item5_subword_sublist {r : ℕ} (e : SourceWord) (owner : Fin e.length → Fin r)
    (i : Fin r) : (subword e owner i).Sublist e := by
  have hFilter (l : List (Fin r × CoefficientRgEdge)) :
      l.filterMap (fun v => if v.1 = i then some v.2 else none) =
        (l.filter fun v => decide (v.1 = i)).map Prod.snd := by
    induction l with
    | nil => rfl
    | cons v l ih => by_cases hv : v.1 = i <;> simp [hv, ih]
  unfold subword
  rw [hFilter]
  have h := (List.filter_sublist (p := fun v : Fin r × CoefficientRgEdge => decide (v.1 = i))
    (l := List.ofFn fun k => (owner k, e.get k))).map Prod.snd
  rwa [List.map_ofFn, show (Prod.snd ∘ fun k => (owner k, e.get k)) = e.get from rfl,
    List.ofFn_get] at h

private theorem centeredContraction_congr_of_subwords {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (A.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (S : SourceWord → Finset Item5InputComponent)
    (U V : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (h : ∀ f : SourceWord, f.Sublist e → U f = V f)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    item5CenteredContraction A mask Z e g S U l x =
      item5CenteredContraction A mask Z e g S V l x := by
  unfold item5CenteredContraction
  apply congrArg (fun z : ℂ => (e.length.factorial : ℂ)⁻¹ *
    ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization A * z)
  apply Finset.sum_congr rfl
  intro owner _
  have hOwner (i : Fin (r + 1)) : U (subword e owner i) = V (subword e owner i) :=
    h _ (item5_subword_sublist e owner i)
  simp only [hOwner]

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- The prepared coefficient at a subword uses just that coefficient
and, at a singleton, the local table entry at its labelled edge. -/
private theorem prepared_eq_of_subword
    (V W : Item5CenteredState D) (H : Hist j)
    (Γ Δ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (w e : SourceWord)
    (he : e.Sublist w) (hO : V.ordinary = W.ordinary)
    (hS : ∀ f : PosWord, (f.1 :: f.2).Sublist w → V.source f = W.source f)
    (hΓ : ∀ f ∈ w, Γ f = Δ f) :
    V.prepared H Γ e = W.prepared H Δ e := by
  cases e with
  | nil => simp only [prepared, ordinaryInput, hO, KernelChart.sourceInput]
  | cons f fs =>
    have hf : f ∈ w := he.subset (List.mem_cons_self ..)
    simp only [prepared, KernelChart.sourceInput, hS (f, fs) he, hΓ f hf]

private theorem component_eq_of_subword
    (V W : Item5CenteredState D) (H : Hist j)
    (Γ Δ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (w e : SourceWord)
    (he : e.Sublist w) (hO : V.ordinary = W.ordinary)
    (hS : ∀ f : PosWord, (f.1 :: f.2).Sublist w → V.source f = W.source f)
    (hΓ : ∀ f ∈ w, Γ f = Δ f) :
    V.component H Γ e = W.component H Δ e := by
  funext kind
  cases kind with
  | regular => simp only [component, hO, V.prepared_eq_of_subword W H Γ Δ w e he hO hS hΓ]
  | mass | oldSlope | kinetic | quartic => rfl

private theorem unalternated_eq_of_subword
    (V W : Item5CenteredState D) (H : Hist j)
    (Γ Δ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p)
    (w e : SourceWord) (he : e.Sublist w) (hO : V.ordinary = W.ordinary)
    (hS : ∀ f : PosWord, (f.1 :: f.2).Sublist w → V.source f = W.source f)
    (hΓ : ∀ f ∈ w, Γ f = Δ f) :
    V.unalternated H Γ F g e = W.unalternated H Δ F g e := by
  funext n l x
  have hColor {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (hn : d.external = n) :
      item5CenteredContraction d.family d.mask
        (F.internalAt (fun i : Fin d.external => x (Fin.cast hn i)) d.pairs)
        e g.value (selection D j) (fun f _ => V.component H Γ f)
        (fun i => l (Fin.cast hn i)) (fun i => x (Fin.cast hn i)) =
      item5CenteredContraction d.family d.mask
        (F.internalAt (fun i : Fin d.external => x (Fin.cast hn i)) d.pairs)
        e g.value (selection D j) (fun f _ => W.component H Δ f)
        (fun i => l (Fin.cast hn i)) (fun i => x (Fin.cast hn i)) := by
    apply centeredContraction_congr_of_subwords
    intro f hf
    funext i
    exact V.component_eq_of_subword W H Γ Δ w f (hf.trans he) hO hS hΓ
  simp only [unalternated, hColor]

/-- One finite successor depends on the incoming ordinary remainder, the
positive subwords, and the local source table at the edges of the original
word. Both results keep the same cutoff and the same covariance. -/
theorem next_eq_on_subwords
    (V W : Item5CenteredState D) (H : Hist j)
    (Γ Δ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5JointWindow) (g : JetKernelOneStepPairingData D.p) (w : SourceWord)
    (hO : V.ordinary = W.ordinary)
    (hS : ∀ f : PosWord, (f.1 :: f.2).Sublist w → V.source f = W.source f)
    (hΓ : ∀ f ∈ w, Γ f = Δ f) :
    (V.next H Γ F g).ordinary = (W.next H Δ F g).ordinary ∧
      ∀ e : PosWord, (e.1 :: e.2).Sublist w →
        (V.next H Γ F g).source e = (W.next H Δ F g).source e := by
  have hOrdInput : V.ordinaryInput H = W.ordinaryInput H := by
    simp only [ordinaryInput, hO]
  have hUnalt := fun e he => V.unalternated_eq_of_subword W H Γ Δ (F.lattice j) g w e he hO hS hΓ
  constructor
  · simp only [next, ordinaryField, hOrdInput, hUnalt [] (List.nil_sublist w)]
  · intro e he
    have hField : V.field H Γ (F.lattice j) g (e.1 :: e.2) =
        W.field H Δ (F.lattice j) g (e.1 :: e.2) := by
      have hPrepared := V.prepared_eq_of_subword W H Γ Δ w (e.1 :: e.2) he hO hS hΓ
      have hContracted := hUnalt (e.1 :: e.2) he
      funext n l x
      unfold Item5CenteredState.field
      rw [hPrepared, hContracted]
    simp only [next, hField]

end Item5CenteredState

/-- The finite recursion to any depth uses the original source word only
through its sublists and the prescribed source entries at its edges. -/
theorem Item5PrimitivePrefix.centeredPrefix_eq_on_subwords {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) (w : SourceWord)
    (hO : X.ordinary = Y.ordinary)
    (hS : ∀ e : PosWord, (e.1 :: e.2).Sublist w → X.initial e = Y.initial e)
    (hH : ∀ t, X.history t = Y.history t) (hG : ∀ t, X.paired t = Y.paired t)
    (hΓ : ∀ t e, e ∈ w → X.source t e = Y.source t e) (j : ℕ) :
    (X.centeredPrefix F j).ordinary = (Y.centeredPrefix F j).ordinary ∧
      ∀ e : PosWord, (e.1 :: e.2).Sublist w →
        (X.centeredPrefix F j).source e = (Y.centeredPrefix F j).source e := by
  induction j with
  | zero => exact ⟨hO, hS⟩
  | succ j ih =>
    simp only [centeredPrefix, hH, hG]
    exact Item5CenteredState.next_eq_on_subwords _ _ _ _ _ _ _ w ih.1 ih.2 (hΓ j)

end TiltedIsing.Impl.RG.Packet3
