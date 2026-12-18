-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMarkedSignedCriterion
public import TiltedIsing.Impl.RG.SelectedMarkedScalarWitness
public import TiltedIsing.Impl.RG.SelectedReceiverBridge
public import TiltedIsing.Impl.Reference.NativeSeedTransfer
public import TiltedIsing.Impl.Reference.W4MarkedFlavorNeutral
public import TiltedIsing.Impl.Reference.W4MarkedUVOrderPhase
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSetwiseLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.Tactic

@[expose] public section

open Classical Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

private theorem q9NativeTopCoefficient_swap_mass
    (T s : ℝ) (hT : 0 < T) [Fact (0 < T)] (hs : 0 < s) (top : NativeUVC3TopDilation)
    (M r : ℕ) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
    (nativeUVC3TopCoefficient T s hT hs top 0 M r χ
      (α ∘ Equiv.swap 0 1) (.inr 0)) Set.univ =
      -(nativeUVC3TopCoefficient T s hT hs top 0 M r χ α (.inr 0)) Set.univ := by
  letI : Fact (0 < T) := ⟨hT⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let ρ : Equiv.Perm (Fin 1) := Equiv.refl _
  have hp : (σ.sumCongr ρ).symm (.inr (0 : Fin 1)) = .inr 0 := by decide
  have h := referenceUV_symmetrizeCoefficient_map_permute
    (fun χ' α' j => nativeUVC3TopOrderedCoefficient (r := r) (f := 2) (m := 1)
      T hT (nativeUVTorusPotential T s hT hs) top 0 M χ' α' j)
    χ α (.inr (0 : Fin 1)) σ ρ
  have hcoeff : nativeUVC3TopCoefficient T s hT hs top 0 M r χ
      (α ∘ σ) (.inr 0) =
      (σ.sign : ℂ) • (nativeUVC3TopCoefficient T s hT hs top 0 M r χ α
        (.inr 0)).map (fun y => y ∘ σ.sumCongr ρ) := by
    simpa [nativeUVC3TopCoefficient, Function.comp_apply, ρ, hp] using h
  have hmeas : Measurable (fun y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
      y ∘ σ.sumCongr ρ) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmass := congrArg (fun μ : VM 2 1 => μ Set.univ) hcoeff
  rw [VectorMeasure.smul_apply, VectorMeasure.map_apply _ hmeas MeasurableSet.univ,
    Set.preimage_univ] at hmass
  have hsign : (σ.sign : ℂ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simpa [hsign, smul_eq_mul] using hmass

private theorem q9MarkedOrders_mass_zero_of_wrongSource
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (b : Bool) (r : ℕ)
    (α : Fin 2 → Bool × Bool)
    (hα : α = nativePositionLocalPairColors b ∨
      α = nativePositionLocalPairColors b ∘ Equiv.swap 0 1)
    (hwb : decide (w = 1) ≠ b) :
    (markedUVOrders D w 2 le_rfl α (r+1)) Set.univ = 0 := by
  let cphase : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
  let a := cphase (decide (w = 1)) /
    (∏ i, if (α i).2 then cphase (α i).1 else 1)
  let μ := markedUVOrders D w 2 le_rfl α (r+1)
  have hturn := markedUVOrders_quarterTurn D w 2 le_rfl α (r+1)
  change a • μ.map (fun x i => (-(x i).2, (x i).1)) = μ at hturn
  have hrot : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
      fun i => (-(x i).2, (x i).1)) := by fun_prop
  have hmass := congrArg (fun ν : VM 2 1 => ν Set.univ) hturn
  rw [VectorMeasure.smul_apply, VectorMeasure.map_apply _ hrot MeasurableSet.univ,
    Set.preimage_univ] at hmass
  have ha : a = -1 := by
    rcases hα with hK | hJ
    · subst α
      cases hwb' : decide (w = 1) <;> cases b <;>
        simp_all [a, cphase, nativePositionLocalPairColors]
    · subst α
      cases hwb' : decide (w = 1) <;> cases b <;>
        simp_all [a, cphase, nativePositionLocalPairColors]
  have hmass' : a * μ Set.univ = μ Set.univ := by
    simpa only [smul_eq_mul] using hmass
  rw [ha] at hmass'
  have hneg : -(μ Set.univ) = μ Set.univ := by simpa using hmass'
  have hadd : μ Set.univ + μ Set.univ = 0 := by
    calc
      μ Set.univ + μ Set.univ = μ Set.univ + -(μ Set.univ) :=
        congrArg (fun z => μ Set.univ + z) hneg.symm
      _ = 0 := by simp
  have hmul : (2 : ℂ) * μ Set.univ = 0 := by simpa [two_mul] using hadd
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

private theorem q9MarkedPositive_mass_formula
    (D : AdaptedInfraredCutoffData) (g : ℝ) (w : ℤˣ)
    (α : Fin 2 → Bool × Bool) (r : ℕ) :
    q9MarkedPositive D g (decide (w = 1)) α r =
      ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
        ((packet7C3ComplexOutgoingDensity D (g : ℂ) 0 w)⁻¹ *
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹) *
        (markedUVOrders D w 2 le_rfl α (r+1)) Set.univ := by
  have hw : (if decide (w = 1) then (1 : ℤˣ) else -1) = w := by
    rcases Int.units_eq_one_or w with h | h <;> simp [h]
  rw [q9MarkedPositive, selectedMarkedUVPositionSeed_word]
  rw [hw]
  change ((((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
        ((packet7C3ComplexOutgoingDensity D (g : ℂ) 0 w)⁻¹ *
          (((packet7InitialRadius D / 2) *
            (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹)) •
        markedUVOrders D w 2 le_rfl α (r+1)) Set.univ = _
  rw [IsSMulApply.smul_apply, smul_eq_mul]

private def q9MarkedLabelCharge (α : Fin 2 → Bool × Bool) (ω : Bool) : ℤ :=
  ∑ i : Fin 2, if (α i).1 = ω then (if (α i).2 then 1 else -1) else 0

private theorem q9MarkedNeutralLabel_canonical (α : Fin 2 → Bool × Bool)
    (hα : ∀ ω, q9MarkedLabelCharge α ω = 0) :
    ∃ b, α = nativePositionLocalPairColors b ∨
      α = nativePositionLocalPairColors b ∘ Equiv.swap 0 1 := by
  classical
  have hF := hα false
  have hT := hα true
  generalize h0 : α 0 = a0
  generalize h1 : α 1 = a1
  rcases a0 with ⟨s0, t0⟩
  rcases a1 with ⟨s1, t1⟩
  have heq : α = ![(s0, t0), (s1, t1)] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [heq] at hF hT ⊢
  cases s0 <;> cases t0 <;> cases s1 <;> cases t1 <;>
    simp_all [q9MarkedLabelCharge, nativePositionLocalPairColors]

private theorem q9MarkedOrders_mass_zero_of_noNeutralLabel
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (α : Fin 2 → Bool × Bool) (r : ℕ)
    (hα : ∀ b, α ≠ nativePositionLocalPairColors b ∧
      α ≠ nativePositionLocalPairColors b ∘ Equiv.swap 0 1) :
    (markedUVOrders D w 2 le_rfl α (r+1)) Set.univ = 0 := by
  have hnot : ¬ ∀ ω, q9MarkedLabelCharge α ω = 0 := by
    intro h
    obtain ⟨b, hb⟩ := q9MarkedNeutralLabel_canonical α h
    rcases hb with hb | hb
    · exact (hα b).1 hb
    · exact (hα b).2 hb
  push_neg at hnot
  obtain ⟨ω, hω⟩ := hnot
  have hz := markedUVOrders_succ_eq_zero_of_chirality D w 2 ⟨le_rfl, even_two⟩ α r ω hω
  exact congrArg (fun μ : VM 2 1 => μ Set.univ) hz

private theorem q9MarkedLabelCharge_comp (α : Fin 2 → Bool × Bool)
    (π : Equiv.Perm (Fin 2)) (ω : Bool) :
    q9MarkedLabelCharge (α ∘ π) ω = q9MarkedLabelCharge α ω := by
  unfold q9MarkedLabelCharge
  exact Fintype.sum_equiv π _ _ fun _ => rfl

private theorem q9MarkedContactWord_mass_zero_of_nonzeroCharge
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (π : Equiv.Perm (Fin 2))
    (ω : Bool) (hω : q9MarkedLabelCharge α ω ≠ 0) :
    (receiverContact D g c 0 2 1
      (fun i => (α (π i), JetMultiIndex.zero)) col) Set.univ = 0 := by
  have hnot (η : Bool) : (α ∘ π) ≠ nativePositionLocalPairColors η := by
    intro he
    have heq := congrArg (fun β => q9MarkedLabelCharge β ω) he
    rw [q9MarkedLabelCharge_comp] at heq
    have hneutral := nativePositionLocalPairColors_chirality η ω
    exact hω (heq.trans hneutral)
  have hnotFun (η : Bool) :
      ((fun k : Fin 2 => α (π k)) : NativePositionLocalLabel 1) ≠
        nativePositionLocalPairColors η := by
    intro he
    apply hnot η
    funext i
    exact congrFun he i
  have hprescribed (η : Bool) :
      nativePositionPrescribedMarkedContacts D g (if η then 1 else -1) 0
        (fun k : Fin 2 => α (π k)) = 0 := by
    let β : NativePositionLocalLabel 1 := fun k : Fin 2 => α (π k)
    have hnotβ : β ≠ nativePositionLocalPairColors η := by
      intro he
      apply hnot η
      funext i
      exact congrFun he i
    change nativePositionPrescribedMarkedContacts D g (if η then 1 else -1) 0 β = 0
    unfold nativePositionPrescribedMarkedContacts
    have hs : decide ((if η then (1 : ℤˣ) else -1) = 1) = η := by
      cases η <;> norm_num
    rw [hs]
    rw [if_neg hnotβ]
  simp [receiverContact, hprescribed]

private theorem q9MarkedContactAction_zero_of_nonzeroCharge
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane)
    (ω : Bool) (hω : q9MarkedLabelCharge α ω ≠ 0) :
    receiverAction D (receiverContact D g c 0) col α p = 0 := by
  rw [q9MarkedContact_signed_eval]
  apply Finset.sum_eq_zero
  intro π hπ
  rw [q9MarkedContactWord_mass_zero_of_nonzeroCharge D g c col α π ω hω]
  simp

private theorem q9FinTwoPerm_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ1 : σ ≠ 1 := by
    intro h
    have he := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
    simp [σ] at he
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
  generalize h0 : π 0 = j at hne
  generalize h1 : π 1 = k at hne
  fin_cases j <;> fin_cases k
  · exact (hne rfl).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i <;> assumption
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [σ] using h0
    · simpa [σ] using h1
  · exact (hne rfl).elim

private theorem q9MarkedContactWord_mass_canonical
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (col : Fin 1 → Fin 3) (b : Bool)
    (hdiv : nativeDivisor D (g : ℂ) 0 ≠ 0)
    (hdensity : ∀ w : ℤˣ, packet9InitialDensity D g w ≠ 0) :
    (receiverContact D g c 0 2 1
      (fun i => (nativePositionLocalPairColors b i, JetMultiIndex.zero)) col) Set.univ =
        c (col 0) b /
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) := by
  rw [receiverContact_markedPair_atoms]
  simp only [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ
    (Set.mem_univ (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ))]
  have hden1 : packet9InitialDensity D g 1 ≠ 0 := hdensity 1
  have hdenm : packet9InitialDensity D g (-1) ≠ 0 := hdensity (-1)
  have hscale :
      (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_pos (half_pos (packet7InitialRadius_pos D))
        (packet7C3Parameters D).sqrtDisc_pos).ne'
  cases b
  · have hneq : (nativePositionLocalPairColors false : NativePositionLocalLabel 1) ≠
        (nativePositionLocalPairColors true : NativePositionLocalLabel 1) := by
      intro he
      have h0 := congrArg (fun β : Fin 2 → Bool × Bool => (β 0).1) he
      change false = true at h0
      cases h0
    simp [nativePositionPrescribedMarkedContacts, hneq,
      packet9InitialDensity, packet7C3ComplexOutgoingDensity_real]
    split_ifs
    all_goals try contradiction
    all_goals
      have hn1 : packet7C3OutgoingDensity D g 0 1 ≠ 0 := by
        simpa [packet9InitialDensity] using hden1
      have hnm : packet7C3OutgoingDensity D g 0 (-1) ≠ 0 := by
        simpa [packet9InitialDensity] using hdenm
      simp [hn1, hnm]
      field_simp [hdiv, hn1, hnm, hscale] <;> ring_nf
  · have hneq : (nativePositionLocalPairColors true : NativePositionLocalLabel 1) ≠
        (nativePositionLocalPairColors false : NativePositionLocalLabel 1) := by
      intro he
      have h0 := congrArg (fun β : Fin 2 → Bool × Bool => (β 0).1) he
      change true = false at h0
      cases h0
    simp [nativePositionPrescribedMarkedContacts, hneq,
      packet9InitialDensity, packet7C3ComplexOutgoingDensity_real]
    split_ifs
    all_goals try contradiction
    all_goals
      have hn1 : packet7C3OutgoingDensity D g 0 1 ≠ 0 := by
        simpa [packet9InitialDensity] using hden1
      have hnm : packet7C3OutgoingDensity D g 0 (-1) ≠ 0 := by
        simpa [packet9InitialDensity] using hdenm
      simp [hn1, hnm]
      field_simp [hdiv, hn1, hnm, hscale] <;> ring_nf

private theorem q9MarkedContactWord_mass_swapped
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (col : Fin 1 → Fin 3) (b : Bool) :
    (receiverContact D g c 0 2 1
      (fun i => (nativePositionLocalPairColors b (Equiv.swap 0 1 i), JetMultiIndex.zero)) col)
        Set.univ = 0 := by
  let β : NativePositionLocalLabel 1 := fun i =>
    nativePositionLocalPairColors b (Equiv.swap 0 1 i)
  have hnot (η : Bool) : β ≠ nativePositionLocalPairColors η := by
    intro he
    have h0 := congrFun he (0 : Fin 2)
    cases b <;> cases η <;>
      norm_num [β, nativePositionLocalPairColors] at h0
  have hprescribed (η : Bool) :
      nativePositionPrescribedMarkedContacts D g (if η then 1 else -1) 0 β = 0 := by
    unfold nativePositionPrescribedMarkedContacts
    have hs : decide ((if η then (1 : ℤˣ) else -1) = 1) = η := by
      cases η <;> norm_num
    rw [hs, if_neg (hnot η)]
  simp [receiverContact, β, hprescribed]

/-- The selected positive order is alternating in its two external labels after
integrating the total mass. -/
theorem q9MarkedOrders_swapMass
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (α : Fin 2 → Bool × Bool) (r : ℕ) :
    (markedUVOrders D w 2 le_rfl (α ∘ Equiv.swap 0 1) (r+1)) Set.univ =
      -(markedUVOrders D w 2 le_rfl α (r+1)) Set.univ := by
  let s := packet7InitialRadius D / 2
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  let Cα (k : ℕ) :=
    let L := referencePlanar_side k
    letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
    nativeUVC3TopCoefficient L s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos D) top 0 k (r+1) χ α (.inr 0)
  let Cβ (k : ℕ) :=
    let L := referencePlanar_side k
    letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
    nativeUVC3TopCoefficient L s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos D) top 0 k (r+1) χ (α ∘ Equiv.swap 0 1) (.inr 0)
  have hlimα : Tendsto (fun k => VectorMeasure.etvDist
      (markedUVOrders D w 2 le_rfl α (r+1)) (Cα k)) atTop (𝓝 0) := by
    simpa only [Cα, s, top, χ] using
      markedUVPositionSeed_finitePeriodCoordinate_tendsto D w 2 le_rfl α r
  have hlimβ : Tendsto (fun k => VectorMeasure.etvDist
      (markedUVOrders D w 2 le_rfl (α ∘ Equiv.swap 0 1) (r+1)) (Cβ k)) atTop (𝓝 0) := by
    simpa only [Cβ, s, top, χ] using
      markedUVPositionSeed_finitePeriodCoordinate_tendsto D w 2 le_rfl
        (α ∘ Equiv.swap 0 1) r
  have hvarα : Tendsto (fun k => (Cα k - markedUVOrders D w 2 le_rfl α (r+1)).variation Set.univ)
      atTop (𝓝 0) := by
    have hcomm := hlimα.congr' (Eventually.of_forall fun k =>
      (VectorMeasure.etvDist_comm _ _).symm)
    simpa only [VectorMeasure.etvDist] using hcomm
  have hvarβ : Tendsto (fun k =>
      (Cβ k - markedUVOrders D w 2 le_rfl (α ∘ Equiv.swap 0 1) (r+1)).variation Set.univ)
      atTop (𝓝 0) := by
    have hcomm := hlimβ.congr' (Eventually.of_forall fun k =>
      (VectorMeasure.etvDist_comm _ _).symm)
    simpa only [VectorMeasure.etvDist] using hcomm
  have hmassα := referencePlanar_setwise_tendsto_of_variation Cα
    (markedUVOrders D w 2 le_rfl α (r+1)) hvarα Set.univ
  have hmassβ := referencePlanar_setwise_tendsto_of_variation Cβ
    (markedUVOrders D w 2 le_rfl (α ∘ Equiv.swap 0 1) (r+1)) hvarβ Set.univ
  have hfinite (k : ℕ) : Cβ k Set.univ = -(Cα k Set.univ) := by
    let L := referencePlanar_side k
    letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
    exact q9NativeTopCoefficient_swap_mass L s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos D) top k (r+1) χ α
  exact tendsto_nhds_unique hmassβ
    (hmassα.neg.congr' (Eventually.of_forall fun k => (hfinite k).symm))

/-- The alternating receiver action is the difference of the two ordered
contact word masses for the two source permutations. -/
theorem q9MarkedContactAction_eq_wordDifference
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane) :
    receiverAction D (receiverContact D g c 0) col α p =
      (receiverContact D g c 0 2 1
        (fun i => (α i, JetMultiIndex.zero)) col) Set.univ -
      (receiverContact D g c 0 2 1
        (fun i => (α (Equiv.swap 0 1 i), JetMultiIndex.zero)) col) Set.univ := by
  rw [q9MarkedContact_signed_eval]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ : σ ≠ 1 := by
    intro h
    have he := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
    simp [σ] at he
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, σ} := by
    simpa [σ] using q9FinTwoPerm_univ
  rw [hperm, Finset.sum_insert (by simpa [Ne.symm hσ]), Finset.sum_singleton]
  have hsign : (σ.sign : ℂ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp [σ, hsign]
  ring

private theorem q9MarkedBare_mass_canonical
    (D : AdaptedInfraredCutoffData) (g : ℝ) (b : Bool) :
    q9MarkedBare D g b (nativePositionLocalPairColors b) =
      (2 : ℂ)⁻¹ * (packet9InitialDensity D g (if b then 1 else -1))⁻¹ *
        ((((packet7InitialRadius D / 2) *
          (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹) := by
  cases b
  · rw [q9MarkedBare]
    have hK : nativePositionLocalPairColors false =
        ![(false, true), (false, false)] := by
      funext i
      fin_cases i <;> rfl
    rw [if_pos hK, selectedMarkedUVPositionSeed_contact_mass]
    simp [packet9InitialDensity]
    ring
  · rw [q9MarkedBare]
    have hK : nativePositionLocalPairColors true =
        ![(true, true), (true, false)] := by
      funext i
      fin_cases i <;> rfl
    rw [if_pos hK, selectedMarkedUVPositionSeed_contact_mass]
    simp [packet9InitialDensity]
    ring

private theorem q9MarkedBare_mass_zero_of_wrongSource
    (D : AdaptedInfraredCutoffData) (g : ℝ) (b b' : Bool)
    (hbb' : b' ≠ b) :
    q9MarkedBare D g b' (nativePositionLocalPairColors b) = 0 := by
  cases b <;> cases b' <;> simp_all [q9MarkedBare, nativePositionLocalPairColors]

private theorem q9MarkedContactAction_canonical
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (col : Fin 1 → Fin 3) (p : Slots 2 1 → Plane) (b : Bool)
    (hd : nativeDivisor D g 0 ≠ 0)
    (hdensity : ∀ w : ℤˣ, packet9InitialDensity D g w ≠ 0) :
    receiverAction D (receiverContact D g c 0) col
      (nativePositionLocalPairColors b) p =
        c (col 0) b /
          (((packet7InitialRadius D / 2) *
            (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) := by
  rw [q9MarkedContactAction_eq_wordDifference]
  rw [q9MarkedContactWord_mass_canonical D g c col b hd hdensity,
    q9MarkedContactWord_mass_swapped D g c col b]
  simp

private theorem q9MarkedSeedHasSum_canonical_of_scalarEvaluation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (source : Fin 3 → Bool → ℂ)
    (V : State) (hs : RestoredSeed D g source (V 0))
    (col : Fin 1 → Fin 3) (p : Slots 2 1 → Plane)
    (b : Bool) (w : ℤˣ) (hwb : decide (w = 1) = b)
    (hd : nativeDivisor D (g : ℂ) 0 ≠ 0)
    (hdensity : ∀ ω : ℤˣ, packet9InitialDensity D g ω ≠ 0)
    (hscalar : nativeDivisor D (g : ℂ) 0 * packet9InitialDensity D g w =
      1 + ∑' r : ℕ, ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
        ((markedUVOrders D w 2 (by decide)
            (fun j => (decide (w = 1), if j = 0 then true else false)) (r+1)) Set.univ -
         (markedUVOrders D w 2 (by decide)
            (fun j => (decide (w = 1), if j = 0 then false else true)) (r+1)) Set.univ)) :
    HasSum (fun r : ℕ => ∑ η : Bool,
        source (col 0) η * q9MarkedPositive D g η
          (nativePositionLocalPairColors b) r)
      (nativeDivisor D (g : ℂ) 0 / 2 *
          receiverAction D (receiverContact D g source 0) col
            (nativePositionLocalPairColors b) p -
        ∑ η : Bool, source (col 0) η * q9MarkedBare D g η
          (nativePositionLocalPairColors b)) := by
  classical
  let α := nativePositionLocalPairColors b
  let n := packet9InitialDensity D g w
  let S : ℂ := (((packet7InitialRadius D / 2) *
    (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
  let z : ℂ := (g : ℂ) / (packet7C3Parameters D).discriminant
  let t : ℕ → ℂ := fun r => z^(r+1) *
    ((markedUVOrders D w 2 (by decide) α (r+1)) Set.univ -
      (markedUVOrders D w 2 (by decide) (α ∘ Equiv.swap 0 1) (r+1)) Set.univ)
  let scaleFactor : ℂ := source (col 0) b *
    ((2 : ℂ)⁻¹ * n⁻¹ * S⁻¹)
  have hK : (fun j => (decide (w = 1), if j = 0 then true else false)) = α := by
    funext j
    fin_cases j <;> simp [α, nativePositionLocalPairColors, hwb]
  have hJ : (fun j => (decide (w = 1), if j = 0 then false else true)) =
      α ∘ Equiv.swap 0 1 := by
    funext j
    fin_cases j <;> simp [α, nativePositionLocalPairColors, hwb]
  have hscalar' : nativeDivisor D (g : ℂ) 0 * n = 1 + ∑' r : ℕ, t r := by
    rw [hK, hJ] at hscalar
    simpa [t, z, n] using hscalar
  have hpos (r : ℕ) : q9MarkedPositive D g b α r =
      z^(r+1) * (n⁻¹ * S⁻¹) *
        (markedUVOrders D w 2 (by decide) α (r+1)) Set.univ := by
    calc
      q9MarkedPositive D g b α r =
          q9MarkedPositive D g (decide (w = 1)) α r := by rw [← hwb]
      _ = _ := by
        simpa [z, n, S, packet9InitialDensity] using
          q9MarkedPositive_mass_formula D g w α r
  have hzero (b' : Bool) (hb' : b' ≠ b) (r : ℕ) :
      q9MarkedPositive D g b' α r = 0 := by
    let w' : ℤˣ := if b' then 1 else -1
    have hw' : decide (w' = 1) = b' := by
      cases b' <;> norm_num [w']
    have hwrong : decide (w' = 1) ≠ b := by simpa [hw'] using hb'
    have horder := q9MarkedOrders_mass_zero_of_wrongSource D w' b r α
      (Or.inl rfl) hwrong
    calc
      q9MarkedPositive D g b' α r =
          q9MarkedPositive D g (decide (w' = 1)) α r := by rw [← hw']
      _ = _ := by rw [q9MarkedPositive_mass_formula D g w' α r, horder]; simp
  have htermsum (r : ℕ) :
      (∑ η : Bool, source (col 0) η * q9MarkedPositive D g η α r) =
        source (col 0) b * q9MarkedPositive D g b α r := by
    rw [Fintype.sum_bool]
    cases b <;> simp [hzero]
  have hbareWrong (b' : Bool) (hb' : b' ≠ b) :
      q9MarkedBare D g b' α = 0 :=
    q9MarkedBare_mass_zero_of_wrongSource D g b b' hb'
  have hbareSum : (∑ η : Bool, source (col 0) η * q9MarkedBare D g η α) =
      source (col 0) b * q9MarkedBare D g b α := by
    rw [Fintype.sum_bool]
    cases b <;> simp [hbareWrong]
  let M := (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ
  let B := ∑ η : Bool, source (col 0) η * q9MarkedBare D g η α
  have hseed : HasSum (fun r : ℕ => ∑ η : Bool,
      source (col 0) η * q9MarkedPositive D g η α r) (M - B) := by
    simpa [M, B, α] using q9MarkedSeedHasSum D g source col α V hs
  have hsingle : HasSum (fun r : ℕ =>
      source (col 0) b * q9MarkedPositive D g b α r) (M - B) :=
    HasSum.congr_fun hseed fun r => (htermsum r).symm
  have hterm (r : ℕ) :
      source (col 0) b * q9MarkedPositive D g b α r = scaleFactor * t r := by
    rw [hpos]
    dsimp [t]
    rw [q9MarkedOrders_swapMass D w α r]
    dsimp [scaleFactor, z, n, S]
    simp [packet9InitialDensity]
    ring
  have htsum : (∑' r : ℕ,
      source (col 0) b * q9MarkedPositive D g b α r) =
        scaleFactor * (nativeDivisor D (g : ℂ) 0 * n - 1) := by
    calc
      _ = ∑' r : ℕ, scaleFactor * t r := by
        apply tsum_congr
        intro r
        exact hterm r
      _ = scaleFactor * ∑' r : ℕ, t r := tsum_mul_left
      _ = _ := by rw [hscalar']; ring
  have hscale : S ≠ 0 := by
    dsimp [S]
    exact Complex.ofReal_ne_zero.mpr
      (mul_pos (half_pos (packet7InitialRadius_pos D))
        (packet7C3Parameters D).sqrtDisc_pos).ne'
  have hw : (if b then (1 : ℤˣ) else -1) = w := by
    have hw0 : (if decide (w = 1) then (1 : ℤˣ) else -1) = w := by
      rcases Int.units_eq_one_or w with h | h <;> simp [h]
    simpa [hwb] using hw0
  have hbareValue : B = scaleFactor := by
    calc
      B = source (col 0) b * q9MarkedBare D g b α := hbareSum
      _ = scaleFactor := by
        rw [q9MarkedBare_mass_canonical D g b]
        dsimp [scaleFactor, n, S]
        rw [hw]
  have hcontact := q9MarkedContactAction_canonical D g source col p b hd hdensity
  have hvalue : M - B = nativeDivisor D (g : ℂ) 0 / 2 *
      receiverAction D (receiverContact D g source 0) col α p - B := by
    calc
      _ = ∑' r : ℕ, source (col 0) b * q9MarkedPositive D g b α r :=
        hsingle.tsum_eq.symm
      _ = scaleFactor * (nativeDivisor D (g : ℂ) 0 * n - 1) := htsum
      _ = _ := by
        rw [hcontact, hbareValue]
        dsimp [scaleFactor, n, S]
        field_simp [hdensity w, hscale] <;> ring_nf
  have hfull : HasSum (fun r : ℕ => ∑ η : Bool,
      source (col 0) η * q9MarkedPositive D g η α r) (M - B) :=
    HasSum.congr_fun hsingle htermsum
  rw [hvalue] at hfull
  dsimp [α] at hfull ⊢
  exact hfull

/-- The signed criterion converts a positive-row `HasSum` into the marked
seed mass identity, with the two contact orientations kept explicit. -/
theorem q9MarkedSeedMass_eq_wordDifference_of_signedHasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : State) (hs : RestoredSeed D g c (V 0)) (col : Fin 1 → Fin 3)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane)
    (hd : nativeDivisor D g 0 ≠ 0)
    (hseries : HasSum (fun r => ∑ b : Bool,
        c (col 0) b * q9MarkedPositive D g b α r)
      (nativeDivisor D g 0 / 2 * receiverAction D (receiverContact D g c 0) col α p -
        ∑ b : Bool, c (col 0) b * q9MarkedBare D g b α)) :
    2 * (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ =
      nativeDivisor D g 0 *
        ((receiverContact D g c 0 2 1
          (fun i => (α i, JetMultiIndex.zero)) col) Set.univ -
         (receiverContact D g c 0 2 1
          (fun i => (α (Equiv.swap 0 1 i), JetMultiIndex.zero)) col) Set.univ) := by
  have hprepared :
      receiverLocalAction D (prepared D g 0 (V 0)) col α p =
        (nativeDivisor D g 0)⁻¹ * receiverLocalAction D (V 0) col α p := by
    rw [q9MarkedLoc, q9MarkedLoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [prepared, nativeDivisor_eq_one_add_stepRatio, smul_eq_mul, mul_left_comm]
  have haction := (q9MarkedSignedCriterion D g c col α V hs p hd).2 hseries
  rw [hprepared, q9MarkedLoc_eq_twoCanonicalSeedMass D g c V hs col α p] at haction
  have hmass : 2 * (V 0) 2 1
      (fun i => (α i, JetMultiIndex.zero)) col Set.univ =
      nativeDivisor D g 0 * receiverAction D (receiverContact D g c 0) col α p := by
    calc
      _ = nativeDivisor D g 0 *
          ((nativeDivisor D g 0)⁻¹ *
            (2 * (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ)) := by
          field_simp [hd]
      _ = _ := congrArg (fun z : ℂ => nativeDivisor D g 0 * z) haction
  rw [q9MarkedContactAction_eq_wordDifference D g c col α p] at hmass
  exact hmass

/-- For every ordered marked label, twice the selected seed mass is the divisor
times the signed difference of the two receiver contacts. The selected scalar
evaluation supplies this identity for both source chiralities. -/
theorem q9MarkedSeedMass_eq_wordDifference_of_scalarEvaluations
    (D : AdaptedInfraredCutoffData) (g : ℝ) (source : Fin 3 → Bool → ℂ)
    (V : State) (hs : RestoredSeed D g source (V 0))
    (col : Fin 1 → Fin 3) (p : Slots 2 1 → Plane)
    (α : Fin 2 → Bool × Bool) (hd : nativeDivisor D (g : ℂ) 0 ≠ 0)
    (hdensity : ∀ w : ℤˣ, packet9InitialDensity D g w ≠ 0)
    (hscalar : ∀ w : ℤˣ,
      nativeDivisor D (g : ℂ) 0 * packet9InitialDensity D g w =
        1 + ∑' r : ℕ, ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
          ((markedUVOrders D w 2 (by decide)
              (fun j => (decide (w = 1), if j = 0 then true else false)) (r+1)) Set.univ -
           (markedUVOrders D w 2 (by decide)
              (fun j => (decide (w = 1), if j = 0 then false else true)) (r+1)) Set.univ)) :
    2 * (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ =
      nativeDivisor D (g : ℂ) 0 *
        ((receiverContact D g source 0 2 1
          (fun i => (α i, JetMultiIndex.zero)) col) Set.univ -
         (receiverContact D g source 0 2 1
          (fun i => (α (Equiv.swap 0 1 i), JetMultiIndex.zero)) col) Set.univ) := by
  by_cases hneutral : ∀ ω, q9MarkedLabelCharge α ω = 0
  · obtain ⟨b, hcanonical⟩ := q9MarkedNeutralLabel_canonical α hneutral
    rcases hcanonical with hK | hJ
    · subst α
      let w : ℤˣ := if b then 1 else -1
      have hwb : decide (w = 1) = b := by cases b <;> norm_num [w]
      have hseries := q9MarkedSeedHasSum_canonical_of_scalarEvaluation
        D g source V hs col p b w hwb hd hdensity (hscalar w)
      exact q9MarkedSeedMass_eq_wordDifference_of_signedHasSum
        D g source V hs col (nativePositionLocalPairColors b) p hd hseries
    · subst α
      let w : ℤˣ := if b then 1 else -1
      let a := nativePositionLocalPairColors b
      have hwb : decide (w = 1) = b := by cases b <;> norm_num [w]
      have hseries := q9MarkedSeedHasSum_canonical_of_scalarEvaluation
        D g source V hs col p b w hwb hd hdensity (hscalar w)
      have hK := q9MarkedSeedMass_eq_wordDifference_of_signedHasSum
        D g source V hs col a p hd hseries
      have hseedSwap : (V 0) 2 1
          (fun i => ((a ∘ Equiv.swap 0 1) i, JetMultiIndex.zero)) col Set.univ =
            -((V 0) 2 1 (fun i => (a i, JetMultiIndex.zero)) col Set.univ) := by
        simpa [Function.comp_apply] using
          q9MarkedSwap_of_seed D g source V hs col a
      have hinvol (i : Fin 2) : Equiv.swap 0 1 (Equiv.swap 0 1 i) = i := by
        fin_cases i <;> decide
      have hcontactSwap :
          receiverAction D (receiverContact D g source 0) col
              (a ∘ Equiv.swap 0 1) p =
            -receiverAction D (receiverContact D g source 0) col a p := by
        rw [q9MarkedContactAction_eq_wordDifference,
          q9MarkedContactAction_eq_wordDifference]
        simp only [Function.comp_apply, hinvol]
        ring
      have hKaction : 2 * (V 0) 2 1
          (fun i => (a i, JetMultiIndex.zero)) col Set.univ =
            nativeDivisor D (g : ℂ) 0 *
              receiverAction D (receiverContact D g source 0) col a p := by
        rw [q9MarkedContactAction_eq_wordDifference]
        exact hK
      have hJaction : 2 * (V 0) 2 1
          (fun i => ((a ∘ Equiv.swap 0 1) i, JetMultiIndex.zero)) col Set.univ =
            nativeDivisor D (g : ℂ) 0 *
              receiverAction D (receiverContact D g source 0) col
                (a ∘ Equiv.swap 0 1) p := by
        calc
          _ = 2 * -((V 0) 2 1 (fun i => (a i, JetMultiIndex.zero)) col Set.univ) := by
            rw [hseedSwap]
          _ = -(2 * (V 0) 2 1 (fun i => (a i, JetMultiIndex.zero)) col Set.univ) := by ring
          _ = -(nativeDivisor D (g : ℂ) 0 *
              receiverAction D (receiverContact D g source 0) col a p) :=
            congrArg Neg.neg hKaction
          _ = nativeDivisor D (g : ℂ) 0 *
              receiverAction D (receiverContact D g source 0) col
                (a ∘ Equiv.swap 0 1) p := by rw [hcontactSwap]; ring
      rw [q9MarkedContactAction_eq_wordDifference] at hJaction
      exact hJaction
  · push_neg at hneutral
    obtain ⟨ω, hω⟩ := hneutral
    have hnot : ∀ b, α ≠ nativePositionLocalPairColors b ∧
        α ≠ nativePositionLocalPairColors b ∘ Equiv.swap 0 1 := by
      intro b
      constructor
      · intro he
        apply hω
        rw [he]
        exact nativePositionLocalPairColors_chirality b ω
      · intro he
        apply hω
        calc
          q9MarkedLabelCharge α ω =
              q9MarkedLabelCharge (nativePositionLocalPairColors b ∘ Equiv.swap 0 1) ω := by
                rw [he]
          _ = q9MarkedLabelCharge (nativePositionLocalPairColors b) ω :=
            q9MarkedLabelCharge_comp _ _ _
          _ = 0 := nativePositionLocalPairColors_chirality b ω
    have hpositive (b : Bool) (r : ℕ) : q9MarkedPositive D g b α r = 0 := by
      let w : ℤˣ := if b then 1 else -1
      have hw : decide (w = 1) = b := by cases b <;> norm_num [w]
      have horder := q9MarkedOrders_mass_zero_of_noNeutralLabel D w α r hnot
      calc
        q9MarkedPositive D g b α r =
            q9MarkedPositive D g (decide (w = 1)) α r := by rw [← hw]
        _ = _ := by rw [q9MarkedPositive_mass_formula D g w α r, horder]; simp
    have hbare (b : Bool) : q9MarkedBare D g b α = 0 := by
      have hK : α ≠ ![(b, true), (b, false)] := by
        intro he
        apply (hnot b).1
        calc
          α = ![(b, true), (b, false)] := he
          _ = nativePositionLocalPairColors b := by
            funext i
            fin_cases i <;> simp [nativePositionLocalPairColors]
      have hJ : α ≠ ![(b, false), (b, true)] := by
        intro he
        apply (hnot b).2
        calc
          α = ![(b, false), (b, true)] := he
          _ = nativePositionLocalPairColors b ∘ Equiv.swap 0 1 := by
            funext i
            fin_cases i <;> simp [nativePositionLocalPairColors]
      simp [q9MarkedBare, hK, hJ]
    have hterms (r : ℕ) :
        (∑ b : Bool, source (col 0) b * q9MarkedPositive D g b α r) = 0 := by
      rw [Fintype.sum_bool]
      simp [hpositive]
    have hbareSum :
        (∑ b : Bool, source (col 0) b * q9MarkedBare D g b α) = 0 := by
      rw [Fintype.sum_bool]
      simp [hbare]
    have hcontact := q9MarkedContactAction_zero_of_nonzeroCharge
      D g source col α p ω hω
    have hzeroSeries : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
    have hseries : HasSum (fun r : ℕ =>
        ∑ b : Bool, source (col 0) b * q9MarkedPositive D g b α r)
        (nativeDivisor D (g : ℂ) 0 / 2 *
          receiverAction D (receiverContact D g source 0) col α p -
          ∑ b : Bool, source (col 0) b * q9MarkedBare D g b α) := by
      have hsum := HasSum.congr_fun hzeroSeries hterms
      have hsum0 : HasSum (fun r : ℕ =>
          ∑ b : Bool, source (col 0) b * q9MarkedPositive D g b α r) 0 := by
        simpa [hpositive] using hsum
      rw [hcontact, hbareSum]
      simpa using hsum0
    exact q9MarkedSeedMass_eq_wordDifference_of_signedHasSum
      D g source V hs col α p hd hseries

/-- On a disc uniform over all selected indices and labels, twice the selected
seed mass is the divisor times the signed difference of the two receiver contacts. -/
theorem q9MarkedSeedMass_eq_wordDifference_selectedDisc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b)
        (source : Fin 3 → Bool → ℂ) (col : Fin 1 → Fin 3)
        (p : Slots 2 1 → Plane) (g : ℝ), ‖(g : ℂ)‖ < δ →
      ∀ L₀ : ℝ, vacuumRatio (packet7C3SelectedChart P i) g L₀ →
      ∀ V : State, RestoredSeed (packet7C3SelectedChart P i) g source (V 0) →
      ∀ α : Fin 2 → Bool × Bool,
        2 * (V 0) 2 1 (fun j => (α j, JetMultiIndex.zero)) col Set.univ =
          nativeDivisor (packet7C3SelectedChart P i) (g : ℂ) 0 *
            ((receiverContact (packet7C3SelectedChart P i) g source 0 2 1
                (fun j => (α j, JetMultiIndex.zero)) col) Set.univ -
             (receiverContact (packet7C3SelectedChart P i) g source 0 2 1
                (fun j => (α (Equiv.swap 0 1 j), JetMultiIndex.zero)) col) Set.univ) := by
  obtain ⟨δ, hδ, hscalar⟩ := selectedNativeUVMarkedScalarEvaluation_on_disc P
  refine ⟨δ, hδ, ?_⟩
  intro i source col p g hg L₀ hratio V hs α
  let D := packet7C3SelectedChart P i
  have hd : nativeDivisor D (g : ℂ) 0 ≠ 0 :=
    nativeDivisor_ne_zero_of_stepRatio_le D (g : ℂ) 0 (hratio.2.1 0)
  have hdensity : ∀ w : ℤˣ, packet9InitialDensity D g w ≠ 0 := hratio.2.2
  have hscalar' : ∀ w : ℤˣ,
      nativeDivisor D (g : ℂ) 0 * packet9InitialDensity D g w =
        1 + ∑' r : ℕ, ((g : ℂ) / (packet7C3Parameters D).discriminant)^(r+1) *
          ((markedUVOrders D w 2 (by decide)
              (fun j => (decide (w = 1), if j = 0 then true else false)) (r+1)) Set.univ -
           (markedUVOrders D w 2 (by decide)
              (fun j => (decide (w = 1), if j = 0 then false else true)) (r+1)) Set.univ) := by
    intro w
    exact hscalar i g hg L₀ hratio w
  exact q9MarkedSeedMass_eq_wordDifference_of_scalarEvaluations
    D g source V hs col p α hd hdensity hscalar'

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
