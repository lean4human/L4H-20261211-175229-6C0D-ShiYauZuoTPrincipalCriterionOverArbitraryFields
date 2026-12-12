-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S0.Certificates.Algebra.ShiYauZuoTPrincipalRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  apply D5.S0.Certificates.Algebra.ShiYauZuoTPrincipalRefutation.result
  intro F fieldF A ringA algebraFA localA noetherianA residue Q I
  exact proposed F A residue Q.count Q.components Q.mul_le I
