import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Rechtsmiddelen

/-!
# Wetboek van Strafvordering, Boek 6: wanneer een beslissing uitvoerbaar is (art. 6:1:16, 6:1:17 en 6:6:21)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 6:1:16 lid 1: de hoofdregel. De uitzonderingen van leden 3–4 en van andere wetten zijn
`andersBepaald`. -/
@[artikel "6:1:16" 1]
def art6_1_16_uitvoerbaar (u : Einduitspraak) (r : Rechtsmiddel) (andersBepaald : Bool) (nu : Dag) :
    Bool :=
  andersBepaald || u.onherroepelijkOp r nu

/-- Art. 6:1:16 lid 2: ontneming pas als de veroordeling waarop zij steunt onherroepelijk is. -/
@[artikel "6:1:16" 2]
def art6_1_16_ontneming (veroordelingOnherroepelijk : Bool) : Bool := veroordelingOnherroepelijk

/-- Een veroordeling die moet worden uitgevoerd (art. 6:1:16 lid 3 en 4). -/
@[artikel "6:1:16" 3, artikel "6:1:16" 4]
structure Uitvoerbaarheid where
  /-- Een mededeling volgens art. 366 is voorgeschreven. -/
  mededelingVoorgeschreven : Bool
  mededelingBetekend : Bool := false
  bijVerstek : Bool
  rechtsmiddelIngesteld : Bool
  /-- Lid 4 onder a. -/
  dadelijkUitvoerbaar : Bool := false
  /-- Lid 4 onder b: volgens het openbaar ministerie staat vast dat het rechtsmiddel te laat was. -/
  teLaatVolgensOM : Bool := false
  /-- Lid 4 onder b: de voorzieningenrechter besliste op verzoek anders. -/
  voorzieningAnders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:1:16 lid 3 en 4: mag de veroordeling al worden uitgevoerd voordat zij onherroepelijk is? Na betekening van de mededeling, of bij verstek zonder
mededelingsplicht meteen; een rechtsmiddel schorst, behalve bij dadelijke uitvoerbaarheid of een te laat rechtsmiddel. -/
@[artikel "6:1:16" 3, artikel "6:1:16" 4]
def Uitvoerbaarheid.voorOnherroepelijk (u : Uitvoerbaarheid) : Bool :=
  u.dadelijkUitvoerbaar ||
    ((if u.mededelingVoorgeschreven then u.mededelingBetekend else u.bijVerstek) &&
      (!u.rechtsmiddelIngesteld || (u.teLaatVolgensOM && !u.voorzieningAnders)))

/-- **Wie te laat in beroep gaat, wordt niet beschermd door zijn beroep**; niet de rechter maar het openbaar ministerie oordeelt eerst of het te laat was. -/
theorem Uitvoerbaarheid.teLaat : (Uitvoerbaarheid.mk true true true true false true false).voorOnherroepelijk = true ∧
    (Uitvoerbaarheid.mk true true true true false false false).voorOnherroepelijk = false := by decide

/-- Art. 6:1:17 lid 1: een strafbeschikking pas veertien dagen na uitreiking in persoon of
toezending, tenzij afstand van verzet is gedaan. -/
@[artikel "6:1:17" 1]
def art6_1_17_lid1_uitvoerbaar (s : Strafbeschikking) (nu : Dag) : Bool :=
  s.afstand.any (fun d => decide (d ≤ nu)) ||
    (vroegste s.inPersoonUitgereikt s.toegezonden).any (fun d => decide (d + 14 ≤ nu))

/-- Art. 6:1:17 lid 2: verzet schorst de uitvoering van een strafbeschikking, tenzij het volgens het openbaar ministerie te laat was; de rechter kan alsnog
schorsen. De schorsing eindigt als het verzet niet-ontvankelijk is. -/
@[artikel "6:1:17" 2]
def art6_1_17_lid2_geschorst (verzet teLaatVolgensOM rechterSchorst nietOntvankelijk : Bool) : Bool :=
  verzet && !nietOntvankelijk && (!teLaatVolgensOM || rechterSchorst)

/-- Art. 6:1:17 lid 3: de proeftijd van een gedragsaanwijzing staat stil tijdens detentie. -/
@[artikel "6:1:17" 3]
def art6_1_17_lid3_einde (einde : Dag) (dagenVast : Nat) : Dag := einde + dagenVast

/-- Art. 6:6:21 leden 1 en 3: het bevel tot tenuitvoerlegging van een voorwaardelijke straf. -/
@[artikel "6:6:21" 1, artikel "6:6:21" 2, artikel "6:6:21" 3]
structure Art6_6_21_Bevel where
  /-- De straf (in maanden vrijheidsstraf) waarvan de tenuitvoerlegging is bevolen. -/
  maandenVrijheidsstraf : Nat
  doorRechter : Bool
  opVorderingOpenbaarMinisterie : Bool
  voorwaardeNietNageleefd : Bool
  /-- Lid 2: in plaats daarvan is een taakstraf gelast. -/
  vervangenDoorTaakstraf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:6:21: een geldig bevel tot tenuitvoerlegging van de vrijheidsstraf zelf. Dit is het
"bevel tot tenuitvoerlegging van een zodanige voorwaardelijke straf" van APV 3:7 lid 2 onder a. -/
@[artikel "6:6:21" 1, artikel "6:6:21" 2, artikel "6:6:21" 3]
def Art6_6_21_Bevel.geldtAlsVrijheidsstraf (b : Art6_6_21_Bevel) : Bool :=
  b.doorRechter && b.opVorderingOpenbaarMinisterie && b.voorwaardeNietNageleefd &&
    !b.vervangenDoorTaakstraf

/-- Art. 6:6:21 lid 4 en 5: het onderzoek zo spoedig mogelijk, en binnen een maand na de vordering als de rechter-commissaris al voorlopig besliste; na een
aanhouding wordt de veroordeelde gehoord. -/
@[artikel "6:6:21" 4, artikel "6:6:21" 5]
def art6_6_21_onderzoekTot (vordering : Dag) (voorlopigBeslist : Bool) : Option Dag := if voorlopigBeslist then some (vordering + 30) else none

/-- Art. 6:6:21 lid 6 en 7: de rechter kan het voorlopige bevel opheffen, en trekt de tijd die de veroordeelde daardoor vastzat af. Lid 7 verwijst naar "het
eerste lid, onder a", maar lid 1 heeft geen onderdelen; bedoeld is lid 1. In dagen. -/
@[artikel "6:6:21" 6, artikel "6:6:21" 7]
def art6_6_21_rest (straf voorlopigVast : Nat) : Nat := straf - voorlopigVast

/-- Art. 6:6:21 lid 8: bij een herroepen voorwaardelijke invrijheidstelling telt de straf door vanaf de aanhouding. Het lid gaat uit van een geschorste
invrijheidstelling, maar art. 6:2:10–6:2:14 kennen geen schorsing meer; art. 6:2:13b lid 5 regelt hetzelfde voor de herroeping door het openbaar ministerie. -/
@[artikel "6:6:21" 8]
def art6_6_21_hervat (aanhouding _herroeping : Dag) : Dag := aanhouding

end Wetgeving.WetboekVanStrafvordering
