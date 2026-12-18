-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSeedStepMass
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedReadoutSum
import Mathlib.Tactic

/-! # The trimmed seed family

Let a family of outgoing words represent `T_j x` under every read invariant under the outgoing
projection, and let one of its words be the `(w,w)` pair atom of amplitude `α`. Removing that
word and appending the merged atom of amplitude `α - p·unitAmp_{j+1}` (`p` the outgoing probe
of `T_j x`) gives a family representing `R_j x` (`nativeSeedTrim_hasSum_of_transferReads`).
The merged amplitude is at most `2/ρ²` times the mass of the remaining words
(`nativeSeedTrim_mergedAmplitude_enorm_le`: the divisor in the unit amplitude cancels the
inverse divisor of the probe bound, and the chart constants cancel), so the mass of the merged
atom is at most twice the mass of the remaining words and the whole trimmed family has mass at
most three times the mass of the remaining words (`nativeSeedTrim_familyMass_le`).

For the native torus shell, the word of the contact row at the pair colours is exactly that
atom (`nativePositionShellRowsT_withContacts_contact_word`). -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Removing one term of a convergent series. -/
theorem hasSum_subtype_ne {ι α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {f : ι → α} {a : α} (h : HasSum f a) (l₀ : ι) :
    HasSum (fun l : {l // l ≠ l₀} => f l) (a - f l₀) := by
  classical
  have h' := h.update l₀ 0
  have hs : Function.support (Function.update f l₀ 0) ⊆ {l | l ≠ l₀} := by
    intro l hl
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_not] at hc
    subst hc
    simp at hl
  have h'' := (hasSum_subtype_iff_of_support_subset hs).mpr h'
  rw [zero_sub, neg_add_eq_sub] at h''
  have e : (Function.update f l₀ 0 ∘ Subtype.val : {l | l ≠ l₀} → α) = fun l : {l | l ≠ l₀} => f l := by
    funext l
    exact Function.update_of_ne l.2 _ _
  rw [e] at h''
  exact h''

/-- **The trimmed seed represents the remainder.** If a family represents `T_j x` under every
read invariant under the outgoing projection and its word at `l₀` is the `(w,w)` pair atom of
amplitude `α`, then the remaining words together with the merged atom of amplitude
`α - p·unitAmp_{j+1}` represent `R_j x`. -/
theorem nativeSeedTrim_hasSum_of_transferReads (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    {ι : Type*} (words : ι → Alg (irDim (packet7InitialRadius D) L))
    (x : Alg (irDim (packet7InitialRadius D) L)) (l₀ : ι) (α : ℂ) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (c/2*L) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
    let p := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    words l₀ = atom α →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
    HasSum (fun l => read (words l)) (read (Q' (nativeReceivingTransfer D g L j x))) →
    HasSum (Sum.elim (fun l : {l // l ≠ l₀} => read (words l))
        (fun _ : Unit => read (atom (α - p * nativeSourceUnitAtomAmplitude D g (j+1)))))
      (read (Q' (nativeReceivingRemainder D g w L j x))) := by
  intro c a atom p Q' h0 read hread h
  have hsub := hasSum_subtype_ne h l₀
  rw [h0] at hsub
  exact hasSum_remainderReads_merged D g w hL j (fun l : {l // l ≠ l₀} => words l) x α read
    hread hsub

/-- The unit amplitude times the probe constant is `2/ρ²`: the divisor and the chart constants
cancel. -/
theorem nativeSourceUnitAtomAmplitude_enorm_mul_probeConstant (D : AdaptedInfraredCutoffData)
    (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ) (hdiv : nativeDivisor D g j ≠ 0) (ρ : ℝ) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    ‖nativeSourceUnitAtomAmplitude D g j‖ₑ *
        ENNReal.ofReal (2 * ‖nativeDivisor D g j‖⁻¹ * (L/(c/2*L))^2 * ‖a‖⁻¹^2 / ρ^2) =
      ENNReal.ofReal (2 / ρ^2) := by
  intro c a
  have hc : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
  have hs := (packet7C3Parameters D).sqrtDisc_pos
  have hX : 0 < (c/2)^3 * (packet7C3Parameters D).sqrtDisc := by positivity
  have hζ : 0 < ‖nativeDivisor D g j‖ := norm_pos_iff.mpr hdiv
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  have hu : ‖nativeSourceUnitAtomAmplitude D g j‖ =
      ‖nativeDivisor D g j‖ * ((c/2)^3 * (packet7C3Parameters D).sqrtDisc)⁻¹ * (c/2)^2 := by
    have hX' : 0 < (packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc := hX
    have hc' : 0 < packet7InitialRadius D := (div_pos_iff_of_pos_right two_pos).mp hc
    simp only [nativeSourceUnitAtomAmplitude, norm_mul, norm_pow, norm_div, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hX'), abs_of_pos hc']
    rfl
  have ha : ‖a‖⁻¹ ^ 2 = (c/2)^3 * (packet7C3Parameters D).sqrtDisc := by
    simp only [a, norm_inv, inv_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hX)]
    exact Real.sq_sqrt hX.le
  rw [hu, ha]
  have hL' : L / (c/2*L) = (c/2)⁻¹ := by field_simp
  rw [hL']
  have hc0 : c ≠ 0 := by linarith
  field_simp

/-- **The merged amplitude is bounded by `2/ρ²` times the mass of the remaining words.** -/
theorem nativeSeedTrim_mergedAmplitude_enorm_le (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hmesh : planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^(j+1))
    (hdiv : nativeDivisor D g (j+1) ≠ 0)
    {ι : Type*} (f : ι → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) (l₀ : ι)
    [∀ l : {l // l ≠ l₀}, IsFiniteMeasure (U l).variation]
    (Tm κ ρ s r : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hπ : Real.pi / (packet7InitialRadius D / 2 * L) ≤ s)
    (x : Alg (irDim (packet7InitialRadius D) L)) (α : ℂ) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (c/2*L) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
    let probe := nativeOutgoingProbe D g w L (j+1)
    let p := probe (nativeReceivingTransfer D g L j x)
    let word (l : ι) := nativeSuccessorPairedJetWord c L (c/2*L) a (β l) (dirs l) (U l)
    word l₀ = atom α →
    HasSum (fun l => probe (word l))
      (probe (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j x))) →
    ‖α - p * nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ ≤
      ENNReal.ofReal (2 / ρ^2) *
        nativeJetFamilyMass (fun l : {l // l ≠ l₀} => f l) Tm κ ρ s r (fun l => dirs l)
          (fun l => U l) := by
  intro c a atom probe p word h0 h
  have hsub := hasSum_subtype_ne h l₀
  rw [h0] at hsub
  have hB := nativeMergedAmplitude_enorm_le D g w hL j hn hmesh hdiv
    (fun l : {l // l ≠ l₀} => f l) (fun l => β l) (fun l => dirs l) (fun l => U l)
    Tm κ ρ s r hκ hρ hs hπ x α hsub
  refine hB.trans (le_of_eq ?_)
  rw [← mul_assoc, nativeSourceUnitAtomAmplitude_enorm_mul_probeConstant D g hL (j+1) hdiv ρ]

/-- The mass of a marked pair atom. -/
theorem nativeJetMass_markedPairAtom (Tm κ ρ s r : ℝ) [Fact (0 < r*Tm)] (hs : 0 < s) (γ : ℂ) :
    nativeJetMass (m := 1) Tm κ ρ s r (fun _ : Fin 2 => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) =
      ENNReal.ofReal (ρ^2) * ‖γ‖ₑ := by
  rw [nativeJetMass_dirac_contact ⟨.inr 0⟩]
  congr 2
  have h0 : ordinaryJetOrder (fun _ : Fin 2 => ([] : List (Fin 2))) = 0 := by
    simp [ordinaryJetOrder]
  rw [h0, Real.sq_sqrt hs.le, zero_add, pow_one]
  field_simp

/-- **The trimmed family has mass at most three times the mass of the remaining words.** -/
theorem nativeSeedTrim_familyMass_le (Tm κ ρ s r : ℝ) [Fact (0 < r*Tm)] (hρ : 0 < ρ)
    (hs : 0 < s) {ι : Type*} (f : ι → ℕ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) (l₀ : ι) (γ : ℂ)
    (hγ : ‖γ‖ₑ ≤ ENNReal.ofReal (2 / ρ^2) *
      nativeJetFamilyMass (fun l : {l // l ≠ l₀} => f l) Tm κ ρ s r (fun l => dirs l)
        (fun l => U l)) :
    nativeJetFamilyMass (fun l : {l // l ≠ l₀} => f l) Tm κ ρ s r (fun l => dirs l)
        (fun l => U l) +
      nativeJetMass (m := 1) Tm κ ρ s r (fun _ : Fin 2 => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤
      3 * nativeJetFamilyMass (fun l : {l // l ≠ l₀} => f l) Tm κ ρ s r (fun l => dirs l)
        (fun l => U l) := by
  set M := nativeJetFamilyMass (fun l : {l // l ≠ l₀} => f l) Tm κ ρ s r (fun l => dirs l)
    (fun l => U l)
  rw [nativeJetMass_markedPairAtom Tm κ ρ s r hs γ]
  have hc : ENNReal.ofReal (ρ^2) * ENNReal.ofReal (2 / ρ^2) = 2 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show ρ^2 * (2/ρ^2) = 2 by field_simp]
    simp
  calc M + ENNReal.ofReal (ρ^2) * ‖γ‖ₑ ≤ M + ENNReal.ofReal (ρ^2) * (ENNReal.ofReal (2/ρ^2) * M) :=
        by gcongr
    _ = 3 * M := by
        rw [← mul_assoc, hc]
        ring

open Classical in
/-- **The trimmed seed step of the torus shell.** Let the marked rows of the native torus shell
represent `T_j x` under every read invariant under the outgoing projection, and let the rows
other than the contact row at the `(w,w)` pair colours (carried rows, Wick rows and the other
contact rows) have mass at most `M < ⊤`. Then there is an amplitude `γ` such that those rows
together with the single `(w,w)` pair atom of amplitude `γ` represent `R_j x`, and the whole
trimmed family has mass at most `3 M`. -/
theorem nativePositionShellSeedTrim_of_transferReads (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let T := (c/2)*L
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)],
    ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
    planeNorm (adaptedMode L (0, 0)) ≤ c / 2^(j+1) →
    nativeDivisor D g (j+1) ≠ 0 →
    Real.pi / T ≤ R/2 →
    ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
      (κ ρ : ℝ), 0 ≤ κ → 0 < ρ → ∀ (x : Alg (irDim c L)),
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let l₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
    let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
    let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L T a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    ∀ M : ℝ≥0∞, M < ⊤ →
    (∑' i : I 1, ∑' b, mass (.carry i b)) +
        (∑' r : ℕ, ∑' p : NativePositionShellTuple I 1 r,
          ∑' l : NativePositionWickBranch labels 1 p,
            mass (.wick r p l.1.val l.1.property l.2)) +
        (∑' l : NativePositionLocalLabel 1, if l = l₀ then 0 else mass (.contact l)) ≤ M →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
      HasSum (fun l => read (word l)) (read (Q' (nativeReceivingTransfer D g L j x)))) →
    ∃ γ : ℂ,
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
        HasSum (Sum.elim (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
            l ≠ .contact l₀} => read (word l))
            (fun _ : Unit => read (atom γ)))
          (read (Q' (nativeReceivingRemainder D g w L j x)))) ∧
      (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
        l ≠ .contact l₀}, mass l) +
          nativeJetMass (m := 1) T κ ρ (R/2) (R/2) (fun _ : Fin 2 => [])
            (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤ 3 * M := by
  intro c R T _ _ _ hn hmesh hdiv hπ I labels U κ ρ hκ hρ x a new rows l₀ mass word atom Q' M hM
    hOther hrep
  have hR : 0 < R/2 := by positivity
  obtain ⟨α, h0⟩ : ∃ α, word (.contact l₀) = atom α := ⟨_, rfl⟩
  have hsub : (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
        l ≠ .contact l₀}, mass l) ≤ M := by
    rw [nativePositionShellLabel_tsum_ne_contact labels 1 l₀ mass]
    exact hOther
  have hFin (l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      l ≠ .contact l₀}) : IsFiniteMeasure (rows 1 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ hρ hR
      (new.positive 1 l) (new.directions 1 l) (rows 1 l)
      (((ENNReal.le_tsum l).trans hsub).trans_lt hM)
  let p := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)
  let γ := α - p * nativeSourceUnitAtomAmplitude D g (j+1)
  refine ⟨γ, fun read hread => nativeSeedTrim_hasSum_of_transferReads D g w hL j word x
    (.contact l₀) α h0 read hread (hrep read hread), ?_⟩
  have hprobe : ∀ Z, nativeOutgoingProbe D g w L (j+1) (Q' Z) = nativeOutgoingProbe D g w L (j+1) Z :=
    nativeOutgoingProbe_lowModeProjection D g w L (j+1) (j+1) hmesh
  have hγ := nativeSeedTrim_mergedAmplitude_enorm_le D g w hL j hn hmesh hdiv
    (fun l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 => new.degree 1 l)
    (fun l => new.colors 1 l) (fun l => new.directions 1 l) (fun l => rows 1 l)
    (.contact l₀) T κ ρ (R/2) (R/2) hκ hρ hR hπ x α h0 (hrep _ hprobe)
  have hT := nativeSeedTrim_familyMass_le T κ ρ (R/2) (R/2) hρ hR
    (fun l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 => new.degree 1 l)
    (fun l => new.directions 1 l) (fun l => rows 1 l) (.contact l₀) γ hγ
  refine hT.trans ?_
  gcongr
  exact hsub

/-! ### The seed labels: an ordinary sector and one marked pair atom -/

section Seed

universe u

/-- The seed index: the ordinary labels in sector `0` and a single marked label. -/
@[expose] def nativeSeedIndex (I₀ : Type u) : Fin 2 → Type u :=
  Fin.cases I₀ (fun _ => PUnit)

/-- Degrees of the seed labels: the marked label is a two-field word. -/
@[expose] def nativeSeedDegree {I₀ : Type u} (deg : I₀ → ℕ) : ∀ m, nativeSeedIndex I₀ m → ℕ :=
  Fin.cases (motive := fun m => nativeSeedIndex I₀ m → ℕ) deg (fun _ _ => 2)

/-- **Seed labels.** The ordinary sector of `ord`, and in the marked sector one pair word of
chirality `χ` without derivatives. -/
@[expose] def nativeSeedLabels {I : Fin 2 → Type u} (ord : NativePositionWordLabels I) (χ : Bool) :
    NativePositionWordLabels (nativeSeedIndex (I 0)) where
  degree := nativeSeedDegree (ord.degree 0)
  colors := Fin.cases (motive := fun m => ∀ i : nativeSeedIndex (I 0) m,
      Fin (nativeSeedDegree (ord.degree 0) m i) → Bool × Bool)
    (ord.colors 0) (fun _ _ => nativePositionLocalPairColors χ)
  directions := Fin.cases (motive := fun m => ∀ i : nativeSeedIndex (I 0) m,
      Fin (nativeSeedDegree (ord.degree 0) m i) → List (Fin 2))
    (ord.directions 0) (fun _ _ _ => [])
  even := Fin.cases (motive := fun m => ∀ i : nativeSeedIndex (I 0) m,
      Even (nativeSeedDegree (ord.degree 0) m i)) (ord.even 0) (fun _ _ => even_two)
  positive := Fin.cases (motive := fun m => ∀ i : nativeSeedIndex (I 0) m,
      0 < nativeSeedDegree (ord.degree 0) m i) (ord.positive 0) (fun _ _ => two_pos)

/-- **Seed words.** The ordinary words `U₀` and the marked pair atom `dirac 0 u`. -/
@[expose] noncomputable def nativeSeedWords {I : Fin 2 → Type u} (ord : NativePositionWordLabels I) (χ : Bool)
    (U₀ : ∀ i : I 0, VectorMeasure ((Fin (ord.degree 0 i) ⊕ Fin 0) → ℝ × ℝ) ℂ) (u : ℂ) :
    NativePositionWords (nativeSeedLabels ord χ) :=
  Fin.cases (motive := fun m => ∀ i : nativeSeedIndex (I 0) m,
      VectorMeasure ((Fin ((nativeSeedLabels ord χ).degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    U₀ (fun _ _ => VectorMeasure.dirac 0 u)

variable {I : Fin 2 → Type u} (ord : NativePositionWordLabels I) (χ : Bool)

theorem nativeSeedLabels_directions_length_le
    (h : ∀ i k, (ord.directions 0 i k).length ≤ 2) :
    ∀ m l k, ((nativeSeedLabels ord χ).directions m l k).length ≤ 2 := by
  intro m l k
  fin_cases m
  · exact h l k
  · exact Nat.zero_le _

theorem nativeSeedLabels_degree_one (h : nativeSeedIndex (I 0) 1) :
    (nativeSeedLabels ord χ).degree 1 h = 2 := rfl

theorem nativeSeedLabels_not_irrelevant (h : nativeSeedIndex (I 0) 1) :
    ¬ NativePositionIrrelevantLabel (nativeSeedLabels ord χ) 1 h := by
  unfold NativePositionIrrelevantLabel
  change ¬ 3 ≤ 2/2 + (ordinaryJetOrder (fun _ : Fin 2 => ([] : List (Fin 2))) + 1)
  simp [ordinaryJetOrder]

theorem nativeSeedWords_one (U₀ : ∀ i : I 0, VectorMeasure ((Fin (ord.degree 0 i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u : ℂ) (h : nativeSeedIndex (I 0) 1) :
    nativeSeedWords ord χ U₀ u 1 h = VectorMeasure.dirac 0 u := rfl

/-- The carried contacts of the seed atom vanish away from its own pair colours. -/
theorem nativeSeedLabels_carryContact_eq_zero (h : nativeSeedIndex (I 0) 1)
    (geometry : NativePositionTrimGeometry) (ζ : ℂ)
    (V : VectorMeasure ((Fin ((nativeSeedLabels ord χ).degree 1 h) ⊕ Fin (1 : Fin 2).val) →
      ℝ × ℝ) ℂ) (l : NativePositionLocalLabel 1)
    (hl : l ≠ nativePositionLocalPairColors χ) :
    nativePositionContactAmplitude (nativePositionCarryTrim (nativeSeedLabels ord χ) h) geometry
      ((nativeSeedLabels ord χ).colors 1 h) ζ V l = 0 :=
  nativePositionContactAmplitude_pairColors_eq_zero (dirs := fun _ => [])
    (nativePositionCarryTrim (nativeSeedLabels ord χ) h) geometry χ ζ V l hl

end Seed

/-- The spatial weight of an atom at the origin is its modulus. -/
theorem lintegral_torusSteinerWeight_dirac_zero {f m : ℕ} (h : Nonempty (Fin f ⊕ Fin m))
    (T κ r : ℝ) [Fact (0 < r*T)] (u : ℂ) :
    ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
      ∂(VectorMeasure.dirac (0 : (Fin f ⊕ Fin m) → ℝ × ℝ) u).variation = ‖u‖ₑ := by
  have hm := nativeJetMass_dirac_contact h T κ 1 1 r (fun _ => []) u
  unfold nativeJetMass at hm
  simpa using hm

/-- **The activity of the seed atom is an `O(1)` chart constant.** With the inverse divisor of
the marked sector, the unit atom has activity `A² / ((c/2)·sqrtDisc)`, independent of `L`,
`g` and the scale. -/
theorem nativeSourceUnitAtom_activity (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hdiv : nativeDivisor D g j ≠ 0) (T κ A R : ℝ) (hR : 0 < R) [Fact (0 < R*T)] :
    ENNReal.ofReal (A^2 * (Real.sqrt R)^2 *
        R^(ordinaryJetOrder (fun _ : Fin 2 => ([] : List (Fin 2))) + 1) / R^2) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
        ∂(((nativeDivisor D g j)⁻¹ ^ (2/2)) •
          VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
            (nativeSourceUnitAtomAmplitude D g j)).variation =
      ENNReal.ofReal (A^2 / (packet7InitialRadius D / 2 * (packet7C3Parameters D).sqrtDisc)) := by
  have hc : 0 < packet7InitialRadius D / 2 := (packet7C3_selectedTopCarrier D).1
  have hs := (packet7C3Parameters D).sqrtDisc_pos
  have hX : 0 < (packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc := by
    positivity
  have hc' : 0 < packet7InitialRadius D := (div_pos_iff_of_pos_right two_pos).mp hc
  rw [vectorMeasure_smul_dirac, lintegral_torusSteinerWeight_dirac_zero ⟨.inr 0⟩,
    ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h0 : ordinaryJetOrder (fun _ : Fin 2 => ([] : List (Fin 2))) = 0 := by
    simp [ordinaryJetOrder]
  have hζ : 0 < ‖nativeDivisor D g j‖ := norm_pos_iff.mpr hdiv
  simp only [h0, zero_add, pow_one, Nat.div_self two_pos, nativeSourceUnitAtomAmplitude, norm_mul,
    norm_inv, norm_pow, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_pos hc', Real.sq_sqrt hR.le]
  field_simp
  ring

/-- **The seed atom represents the unit.** The marked word of the seed labels at chirality
`w = 1` with the unit amplitude is the local source unit `unit_j`, so its outgoing coordinates
sum (trivially, one term) to those of `unit_j`. -/
theorem nativeSeedWords_markedWord_eq {I : Fin 2 → Type*} (ord : NativePositionWordLabels I)
    (U₀ : ∀ i : I 0, VectorMeasure ((Fin (ord.degree 0 i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ) (h : nativeSeedIndex (I 0) 1) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let labels := nativeSeedLabels ord (decide (w = 1))
    nativeSuccessorPairedJetWord c L (c/2*L) a (labels.colors 1 h) (labels.directions 1 h)
      (nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j) 1 h) =
      nativeSourceUnit D g w L j :=
  nativeSourceUnitAtomWord_eq D g w hL j

open Classical in
/-- **The trimmed seed family (item (i)).** For the seed labels (an ordinary sector `U₀` and one
`(w,w)` pair atom carrying the unit amplitude of scale `t`), if the marked rows of the native
torus shell represent `T_t unit_t` under every read invariant under the outgoing projection,
then there is an amplitude `γ` such that the marked rows other than the `(w,w)` contact row,
together with one `(w,w)` pair atom of amplitude `γ`, represent `R_t unit_t`, and this trimmed
family has mass at most `3 (64 C₁ + 40 C₂ W) θ B E`, where `B = A²/((c/2)·sqrtDisc)` is an
`L`- and `g`-independent chart constant and `E` is the ordinary activity of `U₀`. -/
theorem selectedPositionTorusSeedTrim_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := (packet7InitialRadius D/2)*L
        ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g j ≠ 0 →
        nativeDivisor D g (j+1) ≠ 0 →
        ∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)],
        1 < R * T L → ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        planeNorm (adaptedMode L (0, 0)) ≤ c / 2^(j+1) → Real.pi / T L ≤ R/2 →
        ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (ord : NativePositionWordLabels I)
          (U₀ : ∀ i : I 0, VectorMeasure ((Fin (ord.degree 0 i) ⊕ Fin 0) → ℝ × ℝ) ℂ),
          (∀ l k, (ord.directions 0 l k).length ≤ 2) →
        ∀ (ρ A : ℝ), 0 < ρ → ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A →
        (∀ l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
          ∂(U₀ l).variation) < ⊤) →
        let labels := nativeSeedLabels ord (decide (w = 1))
        let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let e (n : Fin 2) (l : nativeSeedIndex (I 0) n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 → (∑' l, e 0 l) < ⊤ →
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows := nativePositionShellRowsT_withContacts labels D g j L U
        let l₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
        let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeSuccessorPairedJetWord c L (T L) a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
        let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (T L) a
          (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
          (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
        let Q' := nativeReceivingLowModeProjection c L (j+1)
        let x := nativeSourceUnit D g w L j
        let C₁ := ENNReal.ofReal (nativePositionTorusTrimCost κ)
        let a₀ := ρ * Real.sqrt (1/2)
        let C₂ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
          ENNReal.ofReal ((min ((a₀ * Real.sqrt R)^2) ((a₀ * Real.sqrt R)^4) * min 1 R)⁻¹) *
          ENNReal.ofReal (R^2/R)
        let wt (l : NativePositionLocalLabel 1) :=
          ENNReal.ofReal (ρ^(nativePositionLocalWordLabels.degree 1 l) *
            (Real.sqrt (R/2))^(nativePositionLocalWordLabels.degree 1 l) *
            (R/2)^(ordinaryJetOrder (nativePositionLocalWordLabels.directions 1 l) +
              (1 : Fin 2).val) / (R/2)^2)
        (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
          HasSum (fun l => read (word l)) (read (Q' (nativeReceivingTransfer D g L j x)))) →
        ∃ γ : ℂ,
          (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
            HasSum (Sum.elim
                (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
                  l ≠ .contact l₀} => read (word l))
                (fun _ : Unit => read (atom γ)))
              (read (Q' (nativeReceivingRemainder D g w L j x)))) ∧
          (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
              l ≠ .contact l₀}, mass l) +
              nativeJetMass (m := 1) (T L) κ ρ (R/2) (R/2) (fun _ : Fin 2 => [])
                (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤
            3 * ((64 * C₁ + 40 * C₂ * ∑' l, wt l) * ENNReal.ofReal θ *
              ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) *
              (∑' l, e 0 l)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, h36⟩ := selectedPositionTorusAtomSector_otherRows_mass_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D c R T hz hdiv hdiv' L hL _ _ _ hRT hn hmesh hπ κ hκ hcap I ord U₀ hDirs ρ A hρ
    hRes hWin0 labels U d e hsmall hOrd new rows l₀ mass a word atom Q' x C₁ a₀ C₂ wt hrep
  have hR : 0 < R := by positivity
  have hB : (∑' h, e 1 h) =
      ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) := by
    rw [show (∑' h, e 1 h) = e 1 PUnit.unit from (hasSum_unique (fun h : PUnit => e 1 h)).tsum_eq]
    exact nativeSourceUnitAtom_activity D g j hdiv (T L) κ A R hR
  have hWin : ∀ n l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
      ∂(U n l).variation) < ⊤ := by
    intro n l
    fin_cases n
    · exact hWin0 l
    · change (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
          (nativeSourceUnitAtomAmplitude D g j)).variation) < ⊤
      rw [lintegral_torusSteinerWeight_dirac_zero ⟨.inr 0⟩]
      exact enorm_lt_top
  have hOther := h36 i g j hz hL hRT κ hκ hcap labels U
    (nativeSeedLabels_directions_length_le ord _ hDirs) (fun _ => rfl)
    (nativeSeedLabels_not_irrelevant ord _) (fun _ => nativeSourceUnitAtomAmplitude D g j)
    (fun _ => rfl) l₀
    (fun h l hl => nativeSeedLabels_carryContact_eq_zero ord _ h _ _ _ l hl) ρ A hρ hRes hWin
    hsmall hOrd (by rw [hB]; exact ENNReal.ofReal_lt_top)
  rw [hB] at hOther
  have hW : (∑' l : NativePositionLocalLabel 1, wt l) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  have hM : (64 * C₁ + 40 * C₂ * ∑' l, wt l) * ENNReal.ofReal θ *
      ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) * (∑' l, e 0 l) < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) hOrd
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, ?_⟩
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ?_) hW.lt_top
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ?_)
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  exact nativePositionShellSeedTrim_of_transferReads D g w hL j hn hmesh hdiv' hπ labels U κ ρ
    hκ.le hρ x _ hM hOther hrep

end TiltedIsing.Impl.Reference.Packet7R1
