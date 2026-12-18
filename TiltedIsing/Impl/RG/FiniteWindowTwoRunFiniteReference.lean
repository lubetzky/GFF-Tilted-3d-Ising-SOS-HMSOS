-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexSpatialRows
public import TiltedIsing.Impl.RG.ScalarMarked
public import TiltedIsing.Impl.RG.WardPlaneSide
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
public import TiltedIsing.Impl.Height.HeightLatticeTestedExpansion
import Mathlib.Tactic

/-! # Finite-reference two-run row utilities

The finite reference cut has a mode-indexed mixed-jet readout, a complete exterior-coordinate
row, and measurable pushforward certificates for spatial displacements. The selected lattice and
plane rows are separate expansions (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; two-run ).
-/

@[expose] public section
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Transfer
open scoped SchwartzMap
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
noncomputable section
local notation "P" => ReferenceSamplingPlane

/-- An integrable complex density defines a spatial push with an exact measurable-set readout.
The identity retains atoms, including the contact at zero (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def spatialPush_of_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → ℂ) (π : X → Y) (hπ : Measurable π)
    (hf : Integrable f μ) : SpatialPush μ f π := by
  let v : ComplexMeasure Y := (μ.withDensityᵥ f).map π
  let b := v.re.totalVariation + v.im.totalVariation
  letI : IsFiniteMeasure b := by dsimp [b]; infer_instance
  have part (s : SignedMeasure Y) (h : s.totalVariation ≪ b) (S) (hs : MeasurableSet S) :
      (∫ y in S, s.rnDeriv b y ∂b) = s S := by
    have ac : s ≪ᵥ b.toENNRealVectorMeasure := by
      rwa [SignedMeasure.absolutelyContinuous_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    rw [← withDensityᵥ_apply (s.integrable_rnDeriv b) hs, s.withDensityᵥ_rnDeriv_eq b ac]
  refine ⟨⟨b, inferInstance, v.rnDeriv b, ?_⟩, hπ, hf, v.integrable_rnDeriv b, ?_⟩
  · have eqf : v.rnDeriv b = fun y =>
        ((v.re.rnDeriv b y : ℝ) : ℂ) + ((v.im.rnDeriv b y : ℝ) : ℂ) * Complex.I :=
        funext fun y => (Complex.re_add_im (v.rnDeriv b y)).symm
    rw [eqf]
    exact (Complex.measurable_ofReal.comp (v.re.measurable_rnDeriv b)).add
      ((Complex.measurable_ofReal.comp (v.im.measurable_rnDeriv b)).mul_const _)
  · intro S hs
    change (∫ y in S, v.rnDeriv b y ∂b) = _
    have hv : v S = ∫ x in π ⁻¹' S, f x ∂μ := by
      rw [show v = (μ.withDensityᵥ f).map π from rfl, VectorMeasure.map_apply _ hπ hs,
        withDensityᵥ_apply hf (hπ hs)]
    rw [← hv]
    apply Complex.ext
    · change RCLike.re (∫ y in S, v.rnDeriv b y ∂b) = (v S).re
      rw [← integral_re (v.integrable_rnDeriv b).integrableOn]
      exact part v.re (Measure.AbsolutelyContinuous.rfl.add_right _) S hs
    · change RCLike.im (∫ y in S, v.rnDeriv b y ∂b) = (v S).im
      rw [← integral_im (v.integrable_rnDeriv b).integrableOn]
      exact part v.im (Measure.AbsolutelyContinuous.rfl.add_right' _) S hs

def scalarGroupPush {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (c : Fin 2 → Fin 3) (t : Fin G.count)
    (hi : Integrable (G.row t c).density (G.row t c).base) :
    SpatialPush (G.row t c).base (G.row t c).density (packet9ScalarFinOneEquiv X) := by
  let e := packet9ScalarFinOneEquiv X
  let R := G.row t c
  letI := R.sigmaFinite
  refine ⟨⟨R.base.map e, ?_, R.density ∘ e.symm,
    R.measurable_density.comp e.symm.measurable⟩, e.measurable, hi, ?_, ?_⟩
  · exact e.sigmaFinite_map
  · apply (integrable_map_equiv e (R.density ∘ e.symm)).2
    simpa only [Function.comp_def, e.symm_apply_apply] using hi
  · intro S _
    simpa using (setIntegral_map_equiv (μ := R.base) e (R.density ∘ e.symm) S)

def pairRowFourier {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (c : Fin 2 → Fin 3) (t : Fin G.count) (p : P) : ℂ :=
  (2 : ℂ) * packet8AnchoredFourier (G.row t c).base
    (fun u => G.position (u 0)) (G.row t c).density p

def pairGroupHasSum {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (c : Fin 2 → Fin 3) (p : P) (full pure : ℂ) : Prop :=
  HasSum (fun t => pairRowFourier G c t p) (full - pure)

def pairRowSumsAt {A B : Type*} (l : A → P → ℂ) (v : B → P → ℂ)
    (L V L₀ V₀ : P → ℂ) (q : P) : Prop :=
  ∀ k, k = q ∨ k = 0 →
    HasSum (fun a => l a k) (L k - L₀ k) ∧ HasSum (fun b => v b k) (V k - V₀ k)

def finitePairValue (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(P, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) :=
  gmt20MixedDerivative (entryShell w g J r j)

/-- The finite reference mixed jet is the sum over the actual retained mode entries. -/
theorem finitePairSum_of_regular (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(P, ℂ))
    (j : ℕ) (h : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    HasSum (fun r => finitePairValue w g J r j)
      (comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        (jointStop w) j) := by
  rw [(packet9EntryShellReadout_of_scalarRegularity w g J j h).2.2]
  exact hasSum_fintype _

def absorbedLineSymbol (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (ω : ℤˣ) (k : ℝ × ℝ) : ℂ :=
  (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j z ω k

theorem absorbedLineSymbol_at_mode (w : Window) (z : ℂ) (j : ℕ)
    (i : Fin (irDim (packet7InitialRadius w.D) w.L)) :
    let u := (irEquiv (packet7InitialRadius w.D) w.L).symm i
    absorbedLineSymbol w.D z j u.2 (adaptedMode w.L u.1.1) =
      (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j z i /
        (w.L : ℂ)^2 := by
  dsimp only
  unfold absorbedLineSymbol GMT20Parameters.shellCovariance GMT20Parameters.shellMultiplier
  unfold GMT20Parameters.modeMomentum
  have h : (w.L : ℂ) ≠ 0 := by exact_mod_cast w.pos.ne'
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

open TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.RG.Packet3

/-- Construct the two-source cut address from one selected Wick history. The ordered source
children, colours, oriented legs, and marked occurrence remain labelled on the resulting tree
(§5.7.1 [`sec:sharp-source-flow`]). -/
def cutSlotAddress {w : Window} {r : Fin 2 → PilotEntry w} {b q : ℕ}
    {black white : Fin q → Fin b}
    (ix : JetKernelOneStepWickHistories black white) (j : ℕ) (ch : Fin b → OccurrenceTree)
    (hs : (vertexShape ix.1.val ix.2.val j ch).ScalesOrdered)
    (childSlot : Fin 2 → Σ i, Located (ch i)) (col : Fin 2 → Fin 3)
    (ds : Fin 2 → Fin 2 → JetLeg)
    (mark : Located (vertexShape ix.1.val ix.2.val j ch))
    (par : ∀ i k, (ds i k).1.val % 2 = k.val)
    (chir : ∀ i k, packet7C3Chirality (referenceLatticeOrientedFlavor w.D
      (infraredLabelFlavor (ds i k).1)) = (r i).2.2) : CutAddress w r :=
  ⟨vertexShape ix.1.val ix.2.val j ch, hs,
    fun i => .descend (childSlot i).1 (childSlot i).2, col, ds, mark, par, chir⟩

/-- A two-source displacement push retains each ordered source ordinal inside its endpoint, so
coincident endpoint locations do not erase the source labels before centering (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
def occurrenceDisplacementPush {w : Window} {r : Fin 2 → PilotEntry w}
    (a : CutAddress w r) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Sub Y] [MeasurableSub₂ Y] {b : ℕ} {s : Fin b → ℕ}
    (slots : Fin 2 ≃ Σ i, Fin (s i)) (μ : Measure X) (f : X → ℂ)
    (pos : (Σ i, Fin (s i)) → Located a.tree → X → Y)
    (hp : ∀ i : Fin 2, Measurable (pos (slots i) (a.source i)))
    (hf : Integrable f μ) :
  SpatialPush μ f (fun x =>
      pos (slots 0) (a.source 0) x - pos (slots 1) (a.source 1) x) :=
  spatialPush_of_integrable μ f _ ((hp 0).sub (hp 1)) hf

def finiteExteriorTerm (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(P, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) :
    Option (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) ×
      Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) → ℂ :=
  let c := packet7InitialRadius w.D
  let prm := packet7C3Parameters w.D
  let h := jointStop w
  let A := entryHistory w g J r
  let U := fun t => if j < h then gmt20NativeShellInput prm c w.L (zAt w g j)
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < h then prm.shellCovariance c w.L j (zAt w g j) else low w h
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 => ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  let Z := scalarPart (partialWick C (expTrunc (substitute (U 0))))
  fun
    | none => scalarPart (partialWick C (expTrunc (substitute (U 0)) * substitute M)) / Z -
        (if j < h then scalarPart M else 0)
    | some (s,t) => (b.repr (D 0) s * b.repr (D 1) t) *
        packet9TwoVertexExteriorConnectedCoefficient C (U 0) Z s t

/-- One finite reference row is the sum of its one-block and ordered exterior-coordinate terms. -/
theorem finiteExterior_hasSum_of_jets (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(P, ℂ)) (r : Fin 2 → PilotEntry w) (j : ℕ)
    (hj : j ≤ jointStop w) (hr : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (he : Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj) :
    HasSum (finiteExteriorTerm w g J r j) (finitePairValue w g J r j) := by
  classical
  change HasSum _ (gmt20MixedDerivative (entryShell w g J r j))
  rw [entry_eq_exterior_of_jets w g J r j hj hr he]
  convert hasSum_fintype (finiteExteriorTerm w g J r j) using 1
  simp only [Fintype.sum_option, Fintype.sum_prod_type] <;>
    first | rfl | exact add_comm _ _

/-- The finite-reference two-source shell is the sum over every ordered mode pair and every
one-block or exterior-coordinate term. This remains a finite Fourier cut; it is not the spatial
lattice or plane marked expansion (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem finiteReferenceMarkedExpansion_of_jets (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(P, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hr : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (he : ∀ r : Fin 2 → PilotEntry w,
      Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj) :
    HasSum (fun a : (Fin 2 → PilotEntry w) ×
      Option (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) ×
        Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) =>
      finiteExteriorTerm w g J a.1 j a.2)
      (comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        (jointStop w) j) := by
  classical
  let f (a : (Fin 2 → PilotEntry w) ×
      Option (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) ×
        Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))) : ℂ :=
    finiteExteriorTerm w g J a.1 j a.2
  have htotal : (∑ a, f a) =
      comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        (jointStop w) j := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ r : Fin 2 → PilotEntry w, finitePairValue w g J r j := by
        apply Finset.sum_congr rfl
        intro r _
        have hrow := finiteExterior_hasSum_of_jets w g J r j hj hr (he r)
        simpa only [f, tsum_fintype] using hrow.tsum_eq
      _ = _ := by
        have hrows := finitePairSum_of_regular w g J j hr
        simpa only [tsum_fintype] using hrows.tsum_eq
  simpa only [f, htotal] using hasSum_fintype f

def finiteAbsorbedOutput (w : Window) (g : ℝ) {m : ℕ} (j : ℕ)
    (A : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) (t : Fin m → ℂ) :=
  let prm := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let z := zAt w g j
  let U := fun u => gmt20NativeShellInput prm c w.L z (logNormalized (A u))
  let W' := fun u => partialWick (prm.shellCovariance c w.L j z)
    (expTrunc (substitute (U u)))
  (logNormalized (W' t), logRatio W' t - scalarPart (U t))

theorem finiteAbsorbedOutput_entry (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(P, ℂ)) (r : Fin 2 → PilotEntry w) (j : ℕ)
    (hj : j < jointStop w) (t : Fin 2 → ℂ) :
    finiteAbsorbedOutput w g j (fun u => entryHistory w g J r u j) t =
      (logNormalized (entryHistory w g J r t (j+1)), entryShell w g J r j t) := by
  simp only [entryShell, if_pos hj] <;> rfl

/-! ### Interfaces for the two selected spatial rows

The finite cut is calibrated to its finite reference jet. The lattice and plane row sums keep
their own local increments; only their centered difference is compared ( two-run ).
-/

def labelledSlotPush {b : ℕ} {s : Fin b → ℕ} (slots : Fin 2 ≃ Σ i, Fin (s i))
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Sub Y] [MeasurableSub₂ Y]
    (μ : Measure X) (f : X → ℂ) (pos : (Σ i, Fin (s i)) → X → Y)
    (hp : ∀ i : Fin 2, Measurable (pos (slots i))) (hi : Integrable f μ) :
    SpatialPush μ f (fun x => pos (slots 0) x - pos (slots 1) x) :=
  spatialPush_of_integrable μ f _ ((hp 0).sub (hp 1)) hi

def finiteReferenceCutSums {I : Type*} (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(P, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ)
    (row : I → P → ℂ) (cut pure : P → ℂ) : Prop :=
  let q := packet9Actual21ModeTransfer w.D w.L (r 0).1 (r 0).2.1
  cut q = finitePairValue w g J r j ∧
  ∀ k, k = q ∨ k = 0 → HasSum (fun a => row a k) (cut k - pure k)

def heightPairRowSums {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r g : ℝ) (c : Fin 3 → Bool → ℂ)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (L : ℕ → Packet9ScalarGroups 1 (ℤ × ℤ)) (V : ℕ → Packet9ScalarGroups 1 P)
    (pure : ℕ → Fin 3 → Fin 3 → P → ℂ) : Prop :=
  Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c Dpl ∧
  ∀ j i t (p : P), p ∈ Metric.ball 0 r →
    let k := packet8Refl p
    let pk : P := WithLp.toLp 2 ![k.1,k.2]
    pairGroupHasSum (L j) ![i,t] p
      (TiltedIsing.Impl.Height.latticeMultiplier
        (fun z : ℤ × ℤ => T.shellPair j ![(z,i),(0,t)]) p) (pure j i t p) ∧
    pairGroupHasSum (V j) ![i,t] pk (Dpl j i t k) (pure j i t p)

theorem centered_of_increments {A B : Type*} (l : A → P → ℂ) (v : B → P → ℂ)
    (L V L₀ V₀ : P → ℂ) (q : P) (h : pairRowSumsAt l v L V L₀ V₀ q)
    (hloc : L₀ q - L₀ 0 = V₀ q - V₀ 0) :
    (L q - V q) - (L 0 - V 0) =
      tsum (fun a : A => l a q - l a 0) - tsum (fun b : B => v b q - v b 0) := by
  obtain ⟨la, va⟩ := h q (Or.inl rfl)
  obtain ⟨lb, vb⟩ := h 0 (Or.inr rfl)
  rw [(la.sub lb).tsum_eq, (va.sub vb).tsum_eq]
  linear_combination hloc

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
