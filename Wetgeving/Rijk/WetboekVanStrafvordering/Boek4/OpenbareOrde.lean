import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding

/-!
# Wetboek van Strafvordering, Boek 4, titel VII en VIII: rechterlijke bevelen voor de openbare orde en ontruiming (art. 540–551a)

Bron: BWBR0001903, toestand van 1 juli 2026. Tijden in dagen.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr Opsomming)

/-- De voorwaarden van art. 540. -/
@[artikel "540" 1, artikel "540" 2]
structure Ordeverstoring where
  heterdaad : Bool
  /-- Lid 2: na bestuurlijke ophouding (art. 154a of 176a Gemeentewet) kort na de ontdekking, met aansluitende aanhouding binnen de termijnen. -/
  naBestuurlijkeOphouding : Bool := false
  ernstigAangerand : Bool
  gewichtigeBezwaren : Bool
  grootGevaarHerhaling : Bool
  deriving DecidableEq, Repr

@[artikel "540" 1, artikel "540" 2]
def Ordeverstoring.maatregelen (o : Ordeverstoring) : Bool :=
  (o.heterdaad || o.naBestuurlijkeOphouding) && o.ernstigAangerand && o.gewichtigeBezwaren && o.grootGevaarHerhaling

/-- Art. 541 en 542 lid 4: de officier laat hem aanhouden en voorleiden; hoogstens twee dagen in verzekering, plus vierentwintig uur schorsing. In
minuten. -/
@[artikel "541" 1, artikel "541" 2, artikel "541" 3, artikel "542" 1, artikel "542" 2, artikel "542" 3, artikel "542" 4]
def art541_maximum (geschorst : Bool) : Nat := etmaal 2 + if geschorst then etmaal 1 else 0

/-- Wat de rechter-commissaris doet (art. 543–545). -/
@[artikel "543" 1, artikel "544", artikel "545" 1]
inductive Ordebeslissing where
  | invrijheidstelling
  /-- Bevelen met bereidverklaring en zekerheid, en vrij. -/
  | bevelenEnVrij
  /-- Inverzekeringstelling voor zeven dagen. -/
  | verzekering
  deriving DecidableEq, Repr

/-- De invoer voor de beslissing van de rechter-commissaris. -/
structure Ordezaak where
  verstoring : Ordeverstoring
  bereidVerklaard : Bool
  zekerheidGesteldOfNietVerlangd : Bool
  /-- Art. 545 lid 1, tweede zin: misdrijf, bevelen helpen niet, en dringend nodig. -/
  bevelenOntoereikend : Bool := false
  misdrijf : Bool := false
  dringendGevorderd : Bool := false
  /-- Er is een dagvaarding uitgereikt om binnen de zeven dagen te verschijnen. -/
  gedagvaardBinnenTermijn : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 543–545: vrij, bevelen of vast?** Vastzetten kan alleen met een dagvaarding op zak; zonder die dagvaarding blijft alleen het bevel over. -/
@[artikel "543" 1, artikel "543" 2, artikel "543" 3, artikel "543" 4, artikel "544", artikel "545" 1, artikel "545" 3]
def Ordezaak.beslissing (z : Ordezaak) : Ordebeslissing :=
  if !z.verstoring.maatregelen then .invrijheidstelling
  else if z.gedagvaardBinnenTermijn &&
      ((!z.bereidVerklaard || !z.zekerheidGesteldOfNietVerlangd) || (z.misdrijf && z.bevelenOntoereikend && z.dringendGevorderd)) then .verzekering
  else .bevelenEnVrij

/-- Zonder dagvaarding nooit in verzekering. -/
theorem art545_dagvaardingNodig (z : Ordezaak) (h : z.gedagvaardBinnenTermijn = false) : z.beslissing ≠ .verzekering := by
  simp only [Ordezaak.beslissing, h, Bool.false_and]
  split <;> simp

/-- Art. 543 lid 5: een bevel mag godsdienst, levensovertuiging of staatkundige vrijheid niet beperken. -/
@[artikel "543" 5]
def art543_bevelToegestaan (beperktGodsdienstOfPolitiek : Bool) : Bool := !beperktGodsdienstOfPolitiek

/-- Art. 545 lid 2: zeven dagen, inclusief de dag van tenuitvoerlegging. -/
@[artikel "545" 2]
def art545_laatsteDag (tenuitvoerlegging : Dag) : Dag := tenuitvoerlegging + 6

/-- **Voor de openbare orde kan een verdachte tien dagen vastzitten zonder bewaring**: twee dagen, een schorsing van een dag en zeven dagen. Daarna
kan geen bewaring volgen (art. 545 lid 5); de zitting moet binnen die zeven dagen vallen. -/
@[artikel "545" 5]
theorem art545_totaal : art541_maximum true + etmaal 7 = etmaal 10 := by decide

/-- Art. 545 lid 4: hoger beroep binnen drie dagen na de tenuitvoerlegging; de rechtbank beslist uiterlijk op de zitting. -/
@[artikel "545" 4]
def art545_beroepTot (tenuitvoerlegging : Dag) : Dag := uitersteDag tenuitvoerlegging 3

/-- Art. 546: vrij als het gevaar geweken is, op bevel van de rechter-commissaris, de rechtbank, of bij vonnis zonder straf. -/
@[artikel "546" 1, artikel "546" 2, artikel "546" 3, artikel "546" 4]
def art546_vrij (gevaarGeweken bevelRC opgeheven vonnisZonderStraf : Bool) : Bool := gevaarGeweken || bevelRC || opgeheven || vonnisZonderStraf

/-- Art. 547 en 548: overtreedt hij de bevelen, dan aanhouden (ook door plaatsen te doorzoeken) en verzekering; de zekerheid kan vervallen. -/
@[artikel "547" 1, artikel "547" 2, artikel "547" 3, artikel "548" 1, artikel "548" 2, artikel "548" 3, artikel "548" 4]
def art548_verzekering (bevelenOvertreden : Bool) : Bool := bevelenOvertreden

/-- Art. 545 lid 4 en 549: de verdachte kan in beroep tegen zijn verzekering; de officier niet tegen de afwijzing van zijn vordering. -/
@[artikel "545" 4, artikel "549"]
def art549_beroepOpen (doorVerdachte : Bool) : Bool := doorVerdachte

/-- Art. 550: ook bij deze inverzekeringstelling wordt een raadsman aangewezen (art. 39). -/
@[artikel "550"]
def art550_raadsman (inVerzekering : Bool) : Bool := inVerzekering

/-- Art. 551 lid 1: misdrijven tegen de staat, aanstotelijke of schadelijke beelden, seksuele misdrijven tegen minderjarigen en mensenhandel. -/
@[artikel "551" 1]
def art551_feiten : Opsomming := srs!"92 t/m 96, 97a t/m 98d, 151d, 151e, 245 t/m 250, 252, 273f"

/-- Art. 551: bij verdenking van deze feiten mogen opsporingsambtenaren voorwerpen vorderen om ze verbeurd te verklaren of te onttrekken, en alle verdachte
plaatsen betreden. -/
@[artikel "551" 1, artikel "551" 2]
def art551_vorderen (feit : Artikelnr) (voorVerbeurdverklaringOfOnttrekking : Bool) : Bool :=
  art551_feiten.bevat feit && voorVerbeurdverklaringOfOnttrekking

/-- **Spionage valt eronder, wraakporno niet.** Voor art. 98d Sr (spionage) en 252 (beelden van seksueel misbruik van kinderen) geldt de bevoegdheid, voor
grooming (art. 251), het bijwonen van een seksuele voorstelling met een kind (art. 253) en wraakporno (art. 254ba) niet. -/
theorem art551_welke : ([sr!"98d", sr!"252"].all (art551_vorderen · true)) = true ∧
    ([sr!"251", sr!"253", sr!"254ba"].any (art551_vorderen · true)) = false := by decide

/-! ## Ontruiming van kraakpanden (art. 551a) -/

/-- De ontruiming na verdenking van huisvredebreuk of kraken. -/
@[artikel "551a" 1, artikel "551a" 2, artikel "551a" 3]
structure Ontruiming where
  /-- Lid 1: verdenking van art. 138, 138a of 139 Sr. -/
  verdenking : Bool
  machtigingRC : Bool
  /-- Lid 3: uren tussen vordering en beslissing. -/
  urenTotBeslissing : Nat
  gehoord : Bool
  gehoordMogelijk : Bool := true
  dringend : Bool := false
  deriving DecidableEq, Repr

/-- Wanneer dringende noodzaak in elk geval bestaat (lid 4). -/
@[artikel "551a" 4]
inductive Ontruimingsnoodzaak where
  /-- a: ook verdacht van art. 138 Sr. -/ | ookHuisvredebreuk
  /-- b -/ | feitTegenRechthebbende
  /-- c -/ | ernstigeOrdeverstoring
  /-- d -/ | gevaarlijkeSituatie
  deriving DecidableEq, Repr

/-- **Art. 551a lid 1–3, 5 en 6: mag worden ontruimd?** Met machtiging, beslist binnen tweeënzeventig uur, na horen zo mogelijk, tenzij dringend. -/
@[artikel "551a" 1, artikel "551a" 2, artikel "551a" 3, artikel "551a" 5, artikel "551a" 6]
def Ontruiming.toegestaan (o : Ontruiming) : Bool :=
  o.verdenking && o.machtigingRC && decide (o.urenTotBeslissing ≤ 72) && (o.gehoord || !o.gehoordMogelijk || o.dringend)

/-- Art. 551a lid 6: hoger beroep binnen veertien dagen, zonder schorsende werking. -/
@[artikel "551a" 6]
def art551a_beroepTot (dagtekening : Dag) : Dag := uitersteDag dagtekening 14

/-- **De krakers kunnen hun pand al kwijt zijn voordat het beroep is behandeld**: het bevel is dadelijk uitvoerbaar en beroep schorst niet. -/
theorem art551a_beroepTeLaat : ({ verdenking := true, machtigingRC := true, urenTotBeslissing := 1, gehoord := false, dringend := true } :
    Ontruiming).toegestaan = true := by decide

end Wetgeving.WetboekVanStrafvordering
