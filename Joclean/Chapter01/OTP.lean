import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.OfMap

-- We define an instance: BitVec n is a fintype using `BitVec.equivFin` - a isomorphism to Fin (2^n)
-- Tbf, I don't really understand why Lean doesn't infer this for BitVec automatically?
instance {n : Nat} : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

noncomputable def PMFBitVec {n : Nat} : PMF (BitVec n) := PMF.uniformOfFintype (BitVec n)

-- Encrypt message with key using xor
def xorEnc {n : Nat} (m : BitVec n) := fun k : BitVec n => m ^^^ k

-- https://joyofcryptography.com/otp/#clm.security
theorem claim141_uniform_otp {n : Nat} (m : BitVec n) :
  PMF.map (xorEnc m) PMFBitVec = PMFBitVec := by

  -- rw? => change map to the "for all" qualitifier
  rw [PMF.ext_iff]

  -- introduce a new ciphertext bitvec
  intro c

  -- rw? => change map into tsum object over probabilities
  rw [PMF.map_apply]

  -- Mulitple strategies didn't work here in the past:
  -- ie. trying to rw? => leads to _ite conversion which leads to lot of complicated if-then-else
  -- nested queries, we later obtain a "∧" goal which can be deconstructed and proven, but i
  -- it is hard to maintain the proof later.
  --
  -- Other approach, we try spliting the sum into valid and invalid cases for
  -- which the "probability" is valid
  -- Current goal:
  --    (∑' (a : BitVec n), if c = xorEnc m a then PMFBitVec a else 0) = PMFBitVec c
  -- We want to prove that when a = k' we get a valid PMF (probability assigned)
  -- Otherwise we get a wrong a = k ≠ k' and we get incorrect probabilty assigned (exfalso proof)
  let k' := c ^^^ m

  -- Useful to get the the c = m ^^^ k' based on the xorEnc
  have h_k'_eq_m_xor_c : c = xorEnc k' m := by
    unfold xorEnc
    simp only [k']
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

  rw [tsum_eq_single k']

  -- First Goal: we have k = k'
  · simp only [h_k'_eq_m_xor_c]
    unfold xorEnc
    rw [BitVec.xor_comm]

    -- PMFBitVec k_valid = PMFBitVec (m ^^^ k_valid)
    -- Probabilities of single vectors are the same, simp works here
    simp [PMFBitVec]

  -- Second Goal: we have k != k'
  · intro k h_neq
    simp only [ite_eq_right_iff, h_k'_eq_m_xor_c]

    -- We want to get from: xorEnc k' m = xorEnc m k
    -- To: k = k' to prove by exfalso

    -- a) We unfold xorEnc to ^^^ on BitVec:  k' ^^^ m = m ^^^ k
    -- b) We reorder the arguments:           m ^^^ k' = m ^^^ k
    -- c) We eliminate the xor by m from both sides, using `xor_right_inj` like in NNG4
    unfold xorEnc
    rw [BitVec.xor_comm, BitVec.xor_right_inj m]

    -- We introduce k' = k'
    intro h_keys_equal

    -- We have both: k = k' and k ≠ k', we can prove by exfalso
    exfalso

    -- We can finish with P and ¬P, we use .symm to fit
    exact h_neq h_keys_equal.symm
