-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Ordered sources, spatial localization, and scalar histories

The spatial recursion uses full kernels.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology
open scoped BigOperators ENNReal

noncomputable section

variable (D : KernelChart)

abbrev SourceWord := List CoefficientRgEdge
abbrev Raw := SourceRGRawKernel
def subword {t : ℕ} (e : SourceWord) (f : Fin e.length → Fin t) (i : Fin t) :=
  (List.ofFn fun k => (f k,e.get k)).filterMap fun v => if v.1 = i then some v.2 else none
def allocate {t : ℕ} (e : SourceWord) (U : SourceWord → Raw) (row : (Fin t → Raw) → ℂ) :=
  (e.length.factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin t,
    (∏ i, (((subword e f i).length.factorial : ℕ) : ℂ)) * row (fun i => U (subword e f i))
def orderedField {p} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord) : Raw :=
  fun n a x => U e n a x + (∑' d : JetKernelOneStepCanonicalSelfIndex,
    sourceRGRawColorContraction g 1 d.datum (fun _ => U e) n a x) +
    ∑' k : ℕ, ∑' d : JetKernelOneStepColorDatum (k+2), ((k+2).factorial : ℂ)⁻¹ *
      allocate e U (fun K => sourceRGRawColorContraction g (k+2) d K n a x)
def pin (K : Raw) : Raw := fun n a x => if ∀ i, i.val = 0 → x i = 0 then K n a x else 0
def connectedScalar {p} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord) :=
  ∑' k : ℕ, ∑' d : SourceRGVacuumColorDatum (k+1), ((k+1).factorial : ℂ)⁻¹ *
    allocate e U (fun K => sourceRGVacuumContraction g (k+1) d
      (fun i => if e = [] ∧ i.val = 0 then pin (K i) else K i))
def anchor (e : CoefficientRgEdge) := -(firstTreePlanarOccurrence (blackVertex e.1)).2
def bilinear (e : CoefficientRgEdge) (K : Raw) : SourceBilinearKernel :=
  fun a m x => K 2 (fun i => (a i,m i)) (fun i => x i + anchor e)
def liftBilinear (e : CoefficientRgEdge) (B : SourceBilinearKernel) : Raw :=
  sourceRGRawSector (fun a x => B (fun i => (a i).1) (fun i => (a i).2) (fun i => x i - anchor e))
def KernelChart.sourceR (k : ℕ) (e : CoefficientRgEdge) (K : Raw) : Raw :=
  let B := bilinear e K
  let R := sourceBilinearAlternating (fun a =>
    @sourceBilinearSpatialRemainder D.sampler D.shell k (B a))
  sourceRGRawAdd K (sourceRGRawSub (liftBilinear e R) (liftBilinear e B))
def sourceLocal (e : CoefficientRgEdge) (l : Fin 2 → Fin 2 → ℂ) : Raw :=
  liftBilinear e (sourceBilinearAlternating fun a m x =>
    if (a 0).val % 2 = 0 ∧ (a 1).val % 2 = 1 ∧ m = (fun _ => JetMultiIndex.zero) ∧ x = 0 then
      2 * l (infraredLabelFlavor (a 0)) (infraredLabelFlavor (a 1)) else 0)
abbrev PosWord := CoefficientRgEdge × SourceWord
def KernelChart.sourceInput {j : ℕ} (u : KernelState D j) (R : PosWord → Raw)
    (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) : SourceWord → Raw
  | [] => (D.input u.1 u.2).value
  | e :: es => sourceRGRawAdd (sourceRGRawNormalize (1+KernelChart.z u.1) (R (e,es)))
      (if j ≠ 0 ∧ es = [] then sourceLocal e (l e) else fun _ _ _ => 0)
def KernelChart.sourceNext {j : ℕ} (h : Hist j) (U : SourceWord → Raw) : PosWord → Raw
  | (e,[]) => D.sourceR (j+1) e (orderedField (D.pair h) U [e])
  | (e,b::bs) => orderedField (D.pair h) U (e::b::bs)
def KernelChart.sourcePrefix (u : (j : ℕ) → KernelState D j) (initial : PosWord → Raw)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) : ℕ → PosWord → Raw
  | 0 => initial
  | j+1 => D.sourceNext (u j).1 (D.sourceInput (u j) (sourcePrefix u initial l j) (l j))
def KernelChart.sourceRead {j : ℕ} (h : Hist j) (U : SourceWord → Raw) (e : CoefficientRgEdge)
    (a : Fin 2 → Fin 4) := sourceBilinearSymbol a (bilinear e (orderedField (D.pair h) U [e]) a) 0

theorem orderedField_nil {p} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) :
    orderedField g U [] = sourceRGRawGaussianStep g (U []) := by
  funext n a x
  simp [orderedField, sourceRGRawGaussianStep, allocate, subword]
theorem repeatedAllocation (e : CoefficientRgEdge) :
    subword [e,e] (fun _ => (0 : Fin 1)) 0 = [e,e] := by
  simp [subword, List.ofFn_succ]

def gaussianRatio {I : Type*} (M : Finset I) (old new : I → ℂ) : ℂ :=
  ∏ i ∈ M, new i / old i
def accumulatedScalar (uv : ℂ) (inc : ℕ → ℂ) (j : ℕ) := uv + ∑ k ∈ Finset.range j, inc k
theorem KernelChart.sourceGraph (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hD : D.shell = A.shell) (j : ℕ) (e : CoefficientRgEdge) (K : Raw) :
    bilinear e (D.sourceR (j+1) e K) = sourceBilinearF54Remainder A (j+1) (bilinear e K) := by
  rcases D with ⟨p,shell,sampler,loc,mult,unitJet,unit_ne⟩
  dsimp at hS hD
  subst sampler
  subst shell
  funext a m x
  simp [KernelChart.sourceR,bilinear,liftBilinear,sourceBilinearF54Remainder,sourceRGRawSector,
    sourceRGRawAdd,sourceRGRawSub]
def SourceLaw (U : PosWord → Raw) : Prop :=
  ∀ e n a x, (∀ σ : Equiv.Perm (Fin n), U e n (a ∘ σ) (x ∘ σ) =
    (Equiv.Perm.sign σ : ℂ) * U e n a x) ∧
    (¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)) → U e n a x = 0)

/-- Source coefficient law with the full-slope history fixed to `D.generated`.
`measuredSource` accepts a supplied history. Physical consumers use
`referenceSourceCoefficientLaw`.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
def KernelChart.sourceCoefficientLaw (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (j : ℕ) :=
  SourceLaw (D.sourcePrefix (D.generated V v) R l j)
def KernelChart.sourceSymmetry (U : PosWord → Raw) : Prop :=
  ∀ (m : ℕ) (e : Fin (m+1) → CoefficientRgEdge) (π : Equiv.Perm (Fin (m+1))),
    U ((e ∘ π) 0,List.ofFn ((e ∘ π) ∘ Fin.succ)) = U (e 0,List.ofFn (e ∘ Fin.succ))
def SourceTranslation (p : Fin 2 → ℝ × ℝ) (U : PosWord → Raw) : Prop :=
  ∀ (m : ℕ) (e f : Fin (m+1) → CoefficientRgEdge) (t : Pt),
    (∀ i, (f i).2 = (e i).2 ∧ anchor (f i) = anchor (e i) + t) →
    ∀ n a x, U (f 0,List.ofFn (f ∘ Fin.succ)) n a (fun i => x i + t) =
      U (e 0,List.ofFn (e ∘ Fin.succ)) n a x * renormalizedLatticeCharacter (jetWordMomentum p a) t
def jointSectorMass (U : SourceWord → Raw) (κ b s : ℝ) (n m : ℕ) : ENNReal :=
  ⨆ y : Pt, ∑' e : {v : Fin (m+1) → CoefficientRgEdge // anchor (v 0) = y},
    ∑' a : Fin n → JetLeg, ∑' x : Fin n → Pt,
      ENNReal.ofReal (‖U (List.ofFn e.val) n a x‖ *
        (b^n / n.factorial) * s ^ (-engineeringDimension n (m+1)) * s ^ jetWordOrder a *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val))))

theorem KernelChart.sourceStepCert (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ j (e : CoefficientRgEdge) (K : Raw),
        let W := bilinear e K
        (∀ a m x (π : Equiv.Perm (Fin 2)), W (a ∘ π) (m ∘ π) (x ∘ π) =
          (Equiv.Perm.sign π : ℂ) * W a m x) →
        sourceBilinearMass κ (infraredScale A.shell j) W < ⊤ →
        let R := bilinear e (D.sourceR (j+1) e K)
        (∀ a, (a 0).val % 2 ≠ (a 1).val % 2 → ∀ q,
           (∀ i, momentumNorm (q i) ≤ jetEnlargedSamplingRadius A (j+1)) →
           sourceBilinearSymbol a (R a) q = D.loc.remainder (m:=1) a (sourceBilinearSymbol a (W a)) q) ∧
        sourceBilinearMass κ (infraredScale A.shell (j+1)) R ≤
          ENNReal.ofReal (C/2) * sourceBilinearMass κ (infraredScale A.shell j) W := by
  obtain ⟨κ₀,h₀,G⟩ := sourceBilinearF54Remainder_spec A
  refine ⟨κ₀,h₀,?_⟩
  intro κ hκ hkk
  obtain ⟨C,hC,g⟩ := G κ hκ hkk
  refine ⟨C,hC,?_⟩
  intro j e K W ha hf R
  dsimp only [R]
  rw [D.sourceGraph A hS hD]
  simpa only [pow_one] using g j 1 le_rfl D.loc W ha hf
theorem repeatedSplit (e : CoefficientRgEdge) :
    subword [e,e] (fun i => (i : Fin 2)) 0 = [e] ∧ subword [e,e] (fun i => (i : Fin 2)) 1 = [e] := by
  simp [subword,List.ofFn_succ]

def KernelChart.measuredSource (u : (j : ℕ) → KernelState D j) (initial : PosWord → Raw)
    (l₀ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
    ℕ → (PosWord → Raw) × (CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
  | 0 => (initial,l₀)
  | j+1 =>
    let old := measuredSource u initial l₀ j
    let U := D.sourceInput (u j) old.1 old.2
    (D.sourceNext (u j).1 U, fun e w w' =>
       D.sourceRead (u j).1 U e ![jetBlackLabel w,jetWhiteLabel w'] /
         (1+KernelChart.z (u (j+1)).1))
def KernelChart.scalarPrefix {I : Type*} (u : (j : ℕ) → KernelState D j) (initial : PosWord → Raw)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (uv : SourceWord → ℂ)
    (modes : ℕ → Finset I) (before after : ℕ → I → ℂ) (word : SourceWord) (j : ℕ) :=
  (accumulatedScalar (uv word) (fun k =>
    let U := D.sourceInput (u k) (D.sourcePrefix u initial l k) (l k)
    connectedScalar (D.pair (u k).1) U word) j,
    if word = [] then ∏ k ∈ Finset.range j, gaussianRatio (modes k) (before k) (after k) else 1)
theorem KernelChart.scalar_nonempty {I : Type*} (u : (j : ℕ) → KernelState D j)
    (initial : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (uv : SourceWord → ℂ) (modes : ℕ → Finset I) (before after : ℕ → I → ℂ)
    (e : CoefficientRgEdge) (es : SourceWord) (j : ℕ) :
    D.scalarPrefix u initial l uv modes before after (e::es) j =
    (uv (e::es) + ∑ k ∈ Finset.range j, connectedScalar (D.pair (u k).1)
      (D.sourceInput (u k) (D.sourcePrefix u initial l k) (l k)) (e::es),1) := by
  simp [KernelChart.scalarPrefix,accumulatedScalar]

end
end TiltedIsing.Impl.RG.Packet3
