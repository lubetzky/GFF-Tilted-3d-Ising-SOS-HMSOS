-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickSignedHistory
import Mathlib.Tactic

/-! # Marked occurrences and signed color and vacuum rows

The spatial recursion uses full kernels.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology Grassmann
open scoped BigOperators ENNReal

noncomputable section

variable (D : KernelChart)

abbrev KernelOcc (t l r : ℕ) := Fin t ⊕ (Fin l ⊕ Fin r × Fin r)
def bbfProduct {t l r} (v : KernelOcc t l r → ℂ) : ℂ :=
  (∏ i, v (.inl i)) * (∏ i, v (.inr (.inl i))) *
    (Matrix.of fun i j => v (.inr (.inr (i,j)))).det
def bbfSlots {t q : ℕ} (b w : Fin q → Fin t) (S : Finset (ForestPair (Fin t)))
    (c : ContractionHistory q S.toList.length) (u : S → ℝ)
    (child : Fin t → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    KernelOcc t S.toList.length (q-S.toList.length) → ℂ :=
  Sum.elim child (Sum.elim (fun i => C (jetKernelOneStepHistoryBlackEmbedding c i)
    (jetKernelOneStepHistoryWhiteEmbedding c i)) (fun ij => wickResidualMatrix S b w C u c ij.1 ij.2))
def markOne {t l r} (a : KernelOcc t l r) (f : ℂ → KernelOcc t l r → ℂ) :=
  deriv (fun s => bbfProduct (fun i => f (if i = a then s else 0) i)) 0
def markTwo {t l r} (a b : KernelOcc t l r) (f : ℂ → ℂ → KernelOcc t l r → ℂ) :=
  deriv (fun s => deriv (fun u => bbfProduct
    (fun i => f (if i = a then s else 0) (if i = b then u else 0) i)) 0) 0
theorem marks_localize {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y)
    (f : ℂ → ℂ → X) (g : ℂ → X) (v : X)
    (hf : ∀ s, HasDerivAt (f s) (g s) 0) (hg : HasDerivAt g v 0) :
    (∀ s, HasDerivAt (fun t => T (f s t)) (T (g s)) 0) ∧
      HasDerivAt (fun s => T (g s)) (T v) 0 :=
  ⟨fun s => T.hasFDerivAt.comp_hasDerivAt _ (hf s), T.hasFDerivAt.comp_hasDerivAt _ hg⟩

inductive Decorations (t l r : ℕ)
  | none
  | one (a : KernelOcc t l r)
  | two (a b : KernelOcc t l r)
def decoratedChannel {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (S : Finset (ForestPair (Fin (s+1)))) (c : ContractionHistory q S.toList.length)
    (C : ℂ → ℂ → Matrix (Fin q) (Fin q) ℂ) (child : ℂ → ℂ → Fin (s+1) → ℂ)
    (d : Decorations (s+1) S.toList.length (q-S.toList.length)) :=
  (a.wickSign * (contractionHistorySign c : ℂ)) *
    (∫ u in Set.Icc (fun _ : S => (0:ℝ)) (fun _ => 1),
      let f := fun x y => bbfSlots a.blackVertex a.whiteVertex S c u (child x y) (C x y)
      match d with
      | .none => bbfProduct (f 0 0)
      | .one i => markOne i (fun x => f x 0)
      | .two i j => markTwo i j f) *
    (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

inductive OccurrenceTree where
  | endpoint (scale : ℕ)
  | vertex (scale t l r : ℕ) (child : Fin t → OccurrenceTree)
inductive Located : OccurrenceTree → Type where
  | endpoint {k} : Located (.endpoint k)
  | line {k t l r ch} (i : Fin l) : Located (.vertex k t l r ch)
  | entry {k t l r ch} (i j : Fin r) : Located (.vertex k t l r ch)
  | descend {k t l r ch} (i : Fin t) (o : Located (ch i)) : Located (.vertex k t l r ch)
def Located.scale : {T : OccurrenceTree} → Located T → ℕ
  | .endpoint k, .endpoint => k
  | .vertex k _ _ _ _, .line _ => k
  | .vertex k _ _ _ _, .entry _ _ => k
  | _, .descend _ o => o.scale
def OccurrenceTree.eval : (T : OccurrenceTree) → (Located T → ℂ) → ℂ
  | .endpoint _, v => v .endpoint
  | .vertex _ t l r ch, v => @bbfProduct t l r (Sum.elim
      (fun i => (ch i).eval (fun o => v (.descend i o)))
      (Sum.elim (fun i => v (.line i)) (fun ij => v (.entry ij.1 ij.2))))
def OccurrenceTree.first (T : OccurrenceTree) (a : Located T) (v : ℂ → Located T → ℂ) :=
  deriv (fun s => T.eval (fun i => v (if i = a then s else 0) i)) 0
def OccurrenceTree.mixed (T : OccurrenceTree) (a b : Located T) (v : ℂ → ℂ → Located T → ℂ) :=
  deriv (fun s => deriv (fun u => T.eval (fun i =>
    v (if i = a then s else 0) (if i = b then u else 0) i)) 0) 0
def vertexShape {t q} (S : Finset (ForestPair (Fin t))) (_ : ContractionHistory q S.toList.length)
    (k : ℕ) (ch : Fin t → OccurrenceTree) :=
  OccurrenceTree.vertex k t S.toList.length (q-S.toList.length) ch
def vertexValues {t q} (b w : Fin q → Fin t) (S : Finset (ForestPair (Fin t)))
    (c : ContractionHistory q S.toList.length) (u : S → ℝ) (C : Matrix (Fin q) (Fin q) ℂ)
    (k : ℕ) (ch : Fin t → OccurrenceTree) (child : (i : Fin t) → Located (ch i) → ℂ) :
    Located (vertexShape S c k ch) → ℂ
  | .line i => C (jetKernelOneStepHistoryBlackEmbedding c i) (jetKernelOneStepHistoryWhiteEmbedding c i)
  | .entry i j => wickResidualMatrix S b w C u c i j
  | .descend i o => child i o
def KernelChart.localizationCLM (j : ℕ) (Q Q' : JetKernelTreeNormParameters) : Prop :=
  ∃ T : JetKernelFiniteInputSpace D.p Q →L[ℂ] JetKernelFiniteInputSpace D.p Q',
    ∀ X, (T X).val = D.rem j X.val
abbrev SourceChartSlot := (Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex) × (Fin 2 → Pt)
def sourceWeight (κ s : ℝ) (u : SourceChartSlot) :=
  s ^ jetWordOrder (fun i => (u.1 i,u.2.1 i)) *
    jetPositionWeight κ s (sourceBilinearAnchor u.2.2).val
def sourceDecode (κ s : ℝ) (v : lp (fun _ : SourceChartSlot => ℂ) 1) : SourceBilinearKernel :=
  fun a m x => v (a,m,x) / (sourceWeight κ s (a,m,x) : ℂ)
def KernelChart.sourceLocalizationCLM (k : ℕ) (κ s t : ℝ) : Prop :=
  let X := lp (fun _ : SourceChartSlot => ℂ) 1
  ∃ T : X →L[ℂ] X, ∀ v : X, sourceDecode κ t (T v) =
    sourceBilinearAlternating (fun a => @sourceBilinearSpatialRemainder D.sampler D.shell k (sourceDecode κ s v a))
def activities (j : ℕ) (θ a₀ : ℝ) (a : ℕ → ℝ) :=
  a₀ * memory θ j 0 + ∑ k ∈ Finset.range (j+1), memory θ j k * a k

abbrev ChannelIx {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n)) :=
  (S : {v // v ∈ wickSpanningTrees (V:=Fin (s+1))}) ×
    {c // c ∈ compatibleContractionHistories S.val.toList a.blackVertex a.whiteVertex}
def decoratedRow {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (ix : ChannelIx a) (d : Decorations (s+1) ix.1.val.toList.length (q-ix.1.val.toList.length))
    (g : ℂ → ℂ → (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : ℂ → ℂ → (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ) (α : Fin n → JetLeg) (x : Fin n → Pt) :=
  jetKernelOneStepAlternating (fun β y =>
    ((s+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
    ∑' z : Fin (q+q) → JetLeg × Pt,
      let pos := jetKernelOneStepOccurrences z β y
      decoratedChannel a ix.1.val ix.2.val
        (fun t u => jetKernelOneStepCovariance (g t u) z)
        (fun t u i => K t u i (fun k => (pos ((a.words i).get k)).1)
          (fun k => (pos ((a.words i).get k)).2)) d) α x
def markedColor {s : ℕ} (d : JetKernelOneStepColorDatum (s+1)) (ix : ChannelIx d.family)
    (marks : Decorations (s+1) ix.1.val.toList.length (d.pairs-ix.1.val.toList.length))
    (g : ℂ → ℂ → (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : ℂ → ℂ → SourceWord → Raw) (e : SourceWord) : Raw :=
  sourceRGRawSector (fun α x =>
    (e.length.factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin (s+1),
      (∏ i, (((subword e f i).length.factorial : ℕ) : ℂ)) *
      decoratedRow d.family ix marks g
        (fun t u => sourceRGRawMaskedInput d.family d.mask (fun i => U t u (subword e f i))) α x)
def markedVacuum {s : ℕ} (d : SourceRGVacuumColorDatum (s+1)) (ix : ChannelIx d.family)
    (g : ℂ → ℂ → (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : ℂ → ℂ → SourceWord → Raw)
    (e : SourceWord) (marks : Decorations (s+1) ix.1.val.toList.length
      (firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack-ix.1.val.toList.length)) :=
  (e.length.factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin (s+1),
    (∏ i, (((subword e f i).length.factorial : ℕ) : ℂ)) *
      decoratedRow d.family ix marks g
        (fun t u => sourceRGRawMaskedInput d.family d.mask
          (fun i => if e = [] ∧ i.val = 0 then pin (U t u (subword e f i)) else U t u (subword e f i)))
        (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)
theorem KernelChart.bilinearMixedOnBox (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ j (e : CoefficientRgEdge)
      (K : ℂ → ℂ → Raw) (a : Fin 2 → Fin 4), (a 0).val % 2 ≠ (a 1).val % 2 →
      ∀ q : Fin 2 → ℝ × ℝ, (∀ i, momentumNorm (q i) ≤ jetEnlargedSamplingRadius A (j+1)) →
      let W := fun s t => bilinear e (K s t)
      (∀ s t b m x (π : Equiv.Perm (Fin 2)), W s t (b ∘ π) (m ∘ π) (x ∘ π) =
        (Equiv.Perm.sign π : ℂ) * W s t b m x) →
      (∀ s t, sourceBilinearMass κ (infraredScale A.shell j) (W s t) < ⊤) →
      deriv (fun s : ℂ => deriv (fun t : ℂ =>
        sourceBilinearSymbol a (bilinear e (D.sourceR (j+1) e (K s t)) a) q) 0) 0 =
      deriv (fun s : ℂ => deriv (fun t : ℂ =>
        sourceBilinearSymbol a (W s t a) q - sourceBilinearSymbol a (W s t a) 0) 0) 0 := by
  obtain ⟨k,hk,H⟩ := D.sourceStepCert A hS hD
  refine ⟨k,hk,?_⟩
  intro κ hκ hkk j e K a ha q hq W hAlt hFin
  obtain ⟨_,_,g⟩ := H κ hκ hkk
  have eq (s t : ℂ) := (g j e (K s t) (hAlt s t) (hFin s t)).1 a ha q hq
  simp only [Loc.remainder,Loc.project_source_bilinear _ _ ha] at eq
  simp_rw [eq]
  rfl

end
end TiltedIsing.Impl.RG.Packet3
