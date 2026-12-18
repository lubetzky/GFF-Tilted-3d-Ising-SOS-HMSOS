-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import TiltedIsing.Impl.Reference.W4DepthOneSmall
import Mathlib.Tactic

/-! # The sector-zero rows of the combined base from the depth-one read

The depth-one read `ordinaryUVDepthOneRead` is stated on the labels of
`nativePositionOrdinaryTrackSeedLabels`, whereas the sector-zero receiving rows of the consumer are
read on the labels of `Packet7W1SelectedCombinedBase`.  The two systems agree in sector zero.  We
relabel along the sectorwise inclusion of the ordinary labels into the combined ones; the induced
map of the shell labels is a bijection in sector zero, and the shell rows are natural for it. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

section Labels

variable {I J C : Fin 2 → Type}

/-- Restrict word data along a sectorwise map of the label sets. -/
def packet7W4LabelsRestrict (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) : NativePositionWordLabels I where
  degree m i := A.degree m (e m i)
  colors m i := A.colors m (e m i)
  directions m i := A.directions m (e m i)
  even m i := A.even m (e m i)
  positive m i := A.positive m (e m i)

/-- The induced map of the shell labels, keeping the Taylor branch, the retained subset and the
local contact labels. -/
noncomputable def packet7W4ShellLabelMap (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) {m : Fin 2} :
    NativePositionShellLabel (packet7W4LabelsRestrict A e) (C := C) m →
      NativePositionShellLabel A (C := C) m
  | .carry i b => .carry (e m i) b
  | .wick r p K hK b => .wick r (fun k => e _ (p k)) K hK b
  | .contact i => .contact i

/-- Injective sectorwise maps induce injective maps of the shell labels. -/
theorem packet7W4ShellLabelMap_injective (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) (he : ∀ m, Function.Injective (e m)) (m : Fin 2) :
    Function.Injective (packet7W4ShellLabelMap A e (C := C) (m := m)) := by
  intro x y h
  cases x <;> cases y <;> simp only [packet7W4ShellLabelMap] at h
  all_goals try contradiction
  case carry.carry i b i' b' =>
    have hi := he m ((NativePositionShellLabel.carry.inj h).1)
    subst i'
    have hb := eq_of_heq ((NativePositionShellLabel.carry.inj h).2)
    subst b'
    rfl
  case wick.wick r p K hK b r' p' K' hK' b' =>
    have hr := (NativePositionShellLabel.wick.inj h).1
    subst r'
    have hp : p = p' := funext fun v => he _ (congrFun
      (eq_of_heq (NativePositionShellLabel.wick.inj h).2.1) v)
    subst p'
    have hSubset := eq_of_heq ((NativePositionShellLabel.wick.inj h).2.2.1)
    subst K'
    have hb := eq_of_heq ((NativePositionShellLabel.wick.inj h).2.2.2)
    subst b'
    rfl
  case contact.contact i i' =>
    cases NativePositionShellLabel.contact.inj h
    rfl

private theorem packet7W4TupleSector_zero {r : ℕ} (i : Fin (r+1)) :
    nativePositionTupleSector (0 : Fin 2) i = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem packet7W4_exists_preimage (e : ∀ m, I m → J m) (he : Function.Surjective (e 0))
    (x : Fin 2) (hx : x = 0) (y : J x) : ∃ z : I x, e x z = y := by
  subst hx
  exact he y

/-- If the sector-zero map is surjective, so is the induced map of the sector-zero shell labels:
every tuple of a sector-zero order has all its entries in sector zero. -/
theorem packet7W4ShellLabelMap_surjective_zero (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) (he : Function.Surjective (e 0)) :
    Function.Surjective (packet7W4ShellLabelMap A e (C := C) (m := 0)) := by
  intro l
  cases l with
  | carry i b =>
    obtain ⟨i', rfl⟩ := he i
    exact ⟨.carry i' b, rfl⟩
  | wick r p K hK b =>
    have hp : ∃ p' : NativePositionShellTuple I 0 r, (fun k => e _ (p' k)) = p :=
      ⟨fun k => (packet7W4_exists_preimage e he _ (packet7W4TupleSector_zero k) (p k)).choose,
        funext fun k => (packet7W4_exists_preimage e he _ (packet7W4TupleSector_zero k)
          (p k)).choose_spec⟩
    obtain ⟨p', rfl⟩ := hp
    exact ⟨.wick r p' K hK b, rfl⟩
  | contact i => exact ⟨.contact i, rfl⟩

/-- The degree, ordered colors and derivative lists determine the word data (this is the statement
of `NativePositionWordLabels.eq_of_wordData` in the `PlaneGradedEmbedding.lean`,
reproved here under its own name). -/
theorem packet7W4Labels_ext {A B : NativePositionWordLabels I}
    (h : ∀ m i,
      (⟨A.degree m i, A.colors m i, A.directions m i⟩ :
        Σ f : ℕ, (Fin f → Bool × Bool) × (Fin f → List (Fin 2))) =
      ⟨B.degree m i, B.colors m i, B.directions m i⟩) : A = B := by
  cases A with
  | mk d c t he hp =>
    cases B with
    | mk d' c' t' he' hp' =>
      have hd : d = d' := funext fun m => funext fun i => congrArg Sigma.fst (h m i)
      subst d'
      have hc : c = c' := funext fun m => funext fun i =>
        congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp (h m i)).2)
      have ht : t = t' := funext fun m => funext fun i =>
        congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp (h m i)).2)
      subst c'
      subst t'
      rfl

/-- Words on equal labels that agree entrywise (up to `HEq`) are `HEq`. -/
theorem packet7W4Words_heq {A A' : NativePositionWordLabels I} (h : A = A')
    (V : NativePositionWords A) (V' : NativePositionWords A')
    (hV : ∀ m i, HEq (V m i) (V' m i)) : HEq V V' := by
  subst h
  exact heq_of_eq (funext fun m => funext fun i => eq_of_heq (hV m i))

/-- **The row of a shell label is natural for the relabeling.**  The restored exterior word of a
sector-zero label of the restricted labels equals that of its image, provided the incoming words
agree entrywise. -/
theorem packet7W4_torusTrackRow_restrict (A : NativePositionWordLabels J) (e : ∀ m, I m → J m)
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hT : 0 < packet7InitialRadius G / 2 * L)
    (Y : NativePositionWords (nativePositionTrackLabels
      (⟨I, packet7W4LabelsRestrict A e⟩ : Σ I : Fin 2 → Type, NativePositionWordLabels I) 1).2)
    (Y' : NativePositionWords (nativePositionTrackLabels
      (⟨J, A⟩ : Σ I : Fin 2 → Type, NativePositionWordLabels I) 1).2)
    (hY : ∀ l, HEq (Y 0 l) (Y' 0 (packet7W4ShellLabelMap A e (C := NativePositionLocalLabel)
      (m := 0) l)))
    (l : NativePositionShellLabel (packet7W4LabelsRestrict A e) (C := NativePositionLocalLabel) 0) :
    nativePositionTorusTrackRow (⟨I, packet7W4LabelsRestrict A e⟩ :
        Σ I : Fin 2 → Type, NativePositionWordLabels I) G 1 L hT 0 Y l =
      nativePositionTorusTrackRow (⟨J, A⟩ : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        G 1 L hT 0 Y' (packet7W4ShellLabelMap A e (C := NativePositionLocalLabel) (m := 0) l) := by
  have : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
  cases l with
  | carry i b =>
    have h := eq_of_heq (hY (.carry i b))
    unfold nativePositionTorusTrackRow
    simp only [packet7W4ShellLabelMap]
    exact congrArg (fun U => nativeSuccessorPairedJetWord (packet7InitialRadius G) L
      (packet7InitialRadius G / 2 * L) _ _ _ U) h
  | wick r p K hK b =>
    have h := eq_of_heq (hY (.wick r p K hK b))
    unfold nativePositionTorusTrackRow
    simp only [packet7W4ShellLabelMap]
    exact congrArg (fun U => nativeSuccessorPairedJetWord (packet7InitialRadius G) L
      (packet7InitialRadius G / 2 * L) _ _ _ U) h
  | contact i =>
    have h := eq_of_heq (hY (.contact i))
    unfold nativePositionTorusTrackRow
    simp only [packet7W4ShellLabelMap]
    exact congrArg (fun U => nativeSuccessorPairedJetWord (packet7InitialRadius G) L
      (packet7InitialRadius G / 2 * L) _ _ _ U) h

section Concrete

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}

/-- The sectorwise inclusion of the ordinary seed labels into the combined labels: the identity in
sector zero, and the empty map in sector one. -/
def packet7W4OrdinaryToCombined (G : AdaptedInfraredCutoffData) :
    ∀ m, nativePositionOrdinaryTrackSeedLabels.1 m → (Packet7W1SelectedCombinedBase G 1).1 m :=
  fun m => Fin.cases (motive := fun m => nativePositionOrdinaryTrackSeedLabels.1 m →
    (Packet7W1SelectedCombinedBase G 1).1 m) (fun x => x) (fun _ x => PEmpty.elim x) m

/-- The ordinary seed labels are the restriction of the combined labels along the inclusion. -/
theorem packet7W4_ordinaryLabels_eq_restrict (G : AdaptedInfraredCutoffData) :
    nativePositionOrdinaryTrackSeedLabels.2 = packet7W4LabelsRestrict
      (Packet7W1SelectedCombinedBase G 1).2 (packet7W4OrdinaryToCombined G) := by
  refine packet7W4Labels_ext fun m i => ?_
  fin_cases m
  · rfl
  · exact PEmpty.elim (show PEmpty from i)

/-- The inclusion of the ordinary labels is injective in every sector. -/
theorem packet7W4OrdinaryToCombined_injective (G : AdaptedInfraredCutoffData) (m : Fin 2) :
    Function.Injective (packet7W4OrdinaryToCombined G m) := by
  fin_cases m
  · exact fun x y h => h
  · exact fun x => PEmpty.elim (show PEmpty from x)

/-- The inclusion of the ordinary labels is surjective in sector zero. -/
theorem packet7W4OrdinaryToCombined_surjective_zero (G : AdaptedInfraredCutoffData) :
    Function.Surjective (packet7W4OrdinaryToCombined G 0) :=
  fun x => ⟨x, rfl⟩

/-- The depth-one read for general labels `base` and incoming words `V₀`, with the target `τ`. -/
def packet7W4DepthOneReadAt (G : AdaptedInfraredCutoffData) (g : ℂ)
    (τ : ∀ L : ℝ, Alg (irDim (packet7InitialRadius G) L))
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (V₀ : NativePositionWords base.2) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G / 2 * L,
    ∀ read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ,
      (∀ X, read (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 X) = read X) →
      HasSum (fun l => read (nativePositionTorusTrackRow base G 1 L hT 0
        (nativePositionPlaneTrack base G g 1 0 V₀ 1) l))
        (read (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 (τ L)))

/-- The depth-one read transports along an equality of the labels and a `HEq` of the words. -/
theorem packet7W4DepthOneReadAt_congr (G : AdaptedInfraredCutoffData) (g : ℂ)
    (τ : ∀ L : ℝ, Alg (irDim (packet7InitialRadius G) L))
    {A A' : NativePositionWordLabels I} (h : A = A')
    (V₀ : NativePositionWords A) (V₀' : NativePositionWords A') (hV : HEq V₀ V₀') :
    packet7W4DepthOneReadAt G g τ ⟨I, A⟩ V₀ → packet7W4DepthOneReadAt G g τ ⟨I, A'⟩ V₀' := by
  subst h
  have := eq_of_heq hV
  subst this
  exact id

/-- The incoming ordinary words of `ordinaryUVDepthOneRead`. -/
noncomputable def packet7W4OrdinaryZeroWords (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    NativePositionWords nativePositionOrdinaryTrackSeedLabels.2 :=
  let G := packet7C3SelectedChart P i
  let Q := packet7C3Parameters G
  let c := packet7InitialRadius G
  let t := c / 2
  let u := g / (Q.discriminant : ℂ)
  let z := nativeStepRatio G g 0
  let a := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let kin := fun ω : ℤˣ =>
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
      nativeCenteredKineticPositions
  Fin.cases (nativeCenteredZeroMeasure z u (selectedOrdinaryUVOrders P i) kin)
    (fun _ e => PEmpty.elim e)

/-- `ordinaryUVDepthOneRead` is the general depth-one read at the ordinary seed labels. -/
theorem packet7W4_depthOneReadAt_of_read (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (h : ordinaryUVDepthOneRead P i g) :
    packet7W4DepthOneReadAt (packet7C3SelectedChart P i) g
      (fun L => packet7C3AntiperiodizeOrdinary (packet7C3SelectedChart P i) L
        (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1))
      nativePositionOrdinaryTrackSeedLabels (packet7W4OrdinaryZeroWords P i g) := h

/-- **The sector-zero rows of the combined base from the depth-one read.**  If
`ordinaryUVDepthOneRead` holds at every `g` with the depth-zero `Prefix` (clause `:347`, proved
for small data by `packet7W4_depthOneRead_small_prefix`), then `Packet7W4SectorZeroRows` holds.
The word identities `Packet7W4DepthZeroWords` and the plane-seed identification are antecedents of
the clause. -/
theorem packet7W4_sectorZeroRows_of_depthOneRead
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ)
    (hRead : ∀ g : ℂ, Prefix (packet7C3SelectedChart P i) R ε g 0 → ordinaryUVDepthOneRead P i g) :
    Packet7W4SectorZeroRows P i R ε κ ρ hκ seedT seedP U V := by
  intro hId hWords g hpre G base
  obtain ⟨-, -, hE, -⟩ := hWords g hpre
  have hRd := packet7W4_depthOneReadAt_of_read P i g.1 (hRead g.1 hpre)
  let e := packet7W4OrdinaryToCombined G
  let Z := packet7W1SelectedCombinedPlaneSeed G g.1 1 (seedP g)
  let V₀ : NativePositionWords (packet7W4LabelsRestrict base.2 e) := fun m x => Z m (e m x)
  have hV : HEq (packet7W4OrdinaryZeroWords P i g.1) V₀ := by
    refine packet7W4Words_heq (packet7W4_ordinaryLabels_eq_restrict G) _ _ fun m x => ?_
    fin_cases m
    · exact heq_of_eq (hId g x).symm
    · exact PEmpty.elim (show PEmpty from x)
  have hRd' := packet7W4DepthOneReadAt_congr G g.1 _
    (packet7W4_ordinaryLabels_eq_restrict G) _ V₀ hV hRd
  filter_upwards [hRd'] with L hL hT read hread
  have hsum := hL hT read hread
  let Φ := packet7W4ShellLabelMap base.2 e (C := NativePositionLocalLabel) (m := 0)
  have hΦ : Function.Bijective Φ :=
    ⟨packet7W4ShellLabelMap_injective _ e (packet7W4OrdinaryToCombined_injective G) 0,
      packet7W4ShellLabelMap_surjective_zero _ e (packet7W4OrdinaryToCombined_surjective_zero G)⟩
  have hY : ∀ l', HEq ((nativePositionPlaneTrack
      (⟨_, packet7W4LabelsRestrict base.2 e⟩ : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      G g.1 1 0 V₀ 1) 0 l')
      ((fun n => Subtype.val (nativePositionPlaneWordsAtPeriod
        (nativePositionTrackLabels base (Nat.succ 0)).2 (packet7InitialRadius G / 2 * L) κ ρ
        (((2 : ℝ)^Nat.succ 0)⁻¹) hκ (V g 0) n)) 0 (Φ l')) := by
    intro l'
    have h := hE (Φ l')
    cases l' <;> exact HEq.trans HEq.rfl (heq_of_eq h.symm)
  have hrows : (fun l => read (nativePositionTorusTrackRow
      (⟨_, packet7W4LabelsRestrict base.2 e⟩ : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      G 1 L hT 0 (nativePositionPlaneTrack
        (⟨_, packet7W4LabelsRestrict base.2 e⟩ : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        G g.1 1 0 V₀ 1) l)) =
      (fun l => read (nativePositionTorusTrackRow base G (Nat.succ 0) L hT 0
        (fun n => Subtype.val (nativePositionPlaneWordsAtPeriod
          (nativePositionTrackLabels base (Nat.succ 0)).2 (packet7InitialRadius G / 2 * L) κ ρ
          (((2 : ℝ)^Nat.succ 0)⁻¹) hκ (V g 0) n)) (Φ l))) :=
    funext fun l => congrArg read
      (packet7W4_torusTrackRow_restrict base.2 e G L hT _ _ hY l)
  rw [hrows] at hsum
  exact (Equiv.ofBijective Φ hΦ).hasSum_iff.mp hsum

/-- **`Packet7W4SectorZeroRows` for small data.**  For members with `s ≤ S` there are thresholds
`ε₀ r₀` such that for `R ≤ r₀`, `ε ≤ ε₀`, every chart, all seeds and all words, the clause holds. -/
theorem packet7W4_sectorZeroRows_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ ε₀ r₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ) (hκ : 0 ≤ κ)
          (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
            NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
          (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
            NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
          (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
          R ≤ r₀ → ε ≤ ε₀ → Packet7W4SectorZeroRows P i R ε κ ρ hκ seedT seedP U V := by
  obtain ⟨S, hS, H⟩ := packet7W4_depthOneRead_small_prefix support hsupport
  refine ⟨S, hS, fun W s b P hs => ?_⟩
  obtain ⟨ε₀, r₀, hε, hr, H'⟩ := H W s b P hs
  exact ⟨ε₀, r₀, hε, hr, fun i R ε κ ρ hκ seedT seedP U V hR hε' =>
    packet7W4_sectorZeroRows_of_depthOneRead P i R ε κ ρ hκ seedT seedP U V
      fun g hpre => H' R ε hR hε' i g hpre⟩

end Concrete

end Labels

end TiltedIsing.Impl.Reference.Packet7R1
