import Basis.Verwijzing

/-!
# Kostenwet invordering rijksbelastingen, art. 2 en 7: aanmaningskosten en bezwaar daartegen

Bron: BWBR0002645, toestand 2024-01-01, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0002645/2024-02-09>

De bedragen van art. 2 veranderen elk jaar (art. 8). Daarom zijn zij een `Aanmaningstarief`, met naast het tarief
van 2024 ook dat van 2022 (toestand 2022-01-01).
-/

namespace Wetgeving.KostenwetInvorderingRijksbelastingen

/-- De twee bedragen van art. 2, in euro. -/
@[artikel "2"]
structure Aanmaningstarief where
  /-- Bij een gevorderde som tot € 454. -/
  laag : Nat
  /-- Bij een gevorderde som van € 454 of meer. -/
  hoog : Nat
  deriving DecidableEq, Repr

@[artikel "2"] def tarief2022 : Aanmaningstarief := ⟨8, 18⟩
@[artikel "2"] def tarief2024 : Aanmaningstarief := ⟨9, 19⟩

/-- Art. 2: de kosten van een aanmaning in euro; de gevorderde som is in eurocent. -/
@[artikel "2"]
def art2_aanmaningskosten (t : Aanmaningstarief) (gevorderdCent : Nat) : Nat :=
  if gevorderdCent < 45400 then t.laag else t.hoog

/-- Art. 7 lid 1: tegen in rekening gebrachte kosten staat bezwaar open bij de ontvanger voor degene van wie zij
worden gevorderd, behalve als zij voortvloeien uit de gerechtelijke tenuitvoerlegging van het dwangbevel. Op bezwaar
en beroep is hoofdstuk V AWR van overeenkomstige toepassing. -/
@[artikel "7" 1]
def art7_lid1_bezwaarMogelijk (vanHemGevorderd uitGerechtelijkeTenuitvoerlegging : Bool) : Bool :=
  vanHemGevorderd && !uitGerechtelijkeTenuitvoerlegging

end Wetgeving.KostenwetInvorderingRijksbelastingen
