import OMAReductions.R_oeis_a328418_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Credit: @gmakoso
theorem OMA.solution : OMA.R_oeis_a328418_R1.H1 := by
  intro g hg
  let q := 2 * g
  have hq : 0 < q := by dsimp [q]; omega
  have hs : q - 1 + 1 = q := by omega
  have hc : (q - 1).Coprime q := by
    have h : (q - 1).Coprime ((q - 1) + 1) := by simp
    simpa only [hs] using h
  obtain ⟨p, _, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hq.ne' hc
  have hmod := hr.add_right 1
  rw [hs] at hmod
  obtain ⟨x, hx⟩ := Nat.modEq_zero_iff_dvd.mp (hmod.trans (dvd_refl q).modEq_zero_nat)
  refine ⟨x, ?_, ?_⟩
  · by_contra! h
    have : x = 0 := by omega
    simp [this] at hx
  · have he : 2 * (g * x) = p + 1 := by simpa [q, Nat.mul_assoc] using hx.symm
    simpa [he] using hp
