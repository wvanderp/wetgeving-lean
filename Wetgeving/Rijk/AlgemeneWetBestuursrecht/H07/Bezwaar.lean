import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.RechtstreeksBeroep

/-!
# Awb, hoofdstuk 7: bezwaar vóór beroep, horen, beslistermijn en kosten

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 7:1–7:3, 7:10 en 7:15.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

De hoorzitting staat in `Horen.lean`, de beslissing op bezwaar en de adviescommissie in `BeslissingOpBezwaar.lean`.
-/

namespace Wetgeving.Awb

/-! ## Afdeling 7.1: bezwaar vóór beroep -/

/-- Een besluit, voor zover art. 7:1 lid 1 er verschil tussen maakt. -/
@[artikel "7:1" 1]
structure Art7_1_Besluit where
  /-- a: genomen in bezwaar of in administratief beroep. -/
  inBezwaarOfAdministratiefBeroep : Bool := false
  /-- b: aan goedkeuring onderworpen. -/
  goedkeuringNodig : Bool := false
  /-- c: een goedkeuring of een weigering daarvan. -/
  goedkeuringOfWeigering : Bool := false
  /-- d: voorbereid met afdeling 3.4. -/
  afdeling3_4 : Bool := false
  /-- e: genomen na een uitspraak die afdeling 3.4 (deels) buiten toepassing liet (art. 8:72 lid 4 onder a). -/
  naUitspraakZonderAfdeling3_4 : Bool := false
  /-- f: het beroep gaat over niet tijdig beslissen. -/
  nietTijdig : Bool := false
  /-- g: het voorschrift waarop het besluit berust; opgezocht in bijlage 1. -/
  grondslag : Besluitgrondslag

/-- Art. 7:1 lid 1: moet eerst bezwaar worden gemaakt? Art. 7:1a kent nog een uitweg, met instemming van het
bestuursorgaan. -/
@[artikel "7:1" 1]
def art7_1_eerstBezwaar (b : Art7_1_Besluit) : Bool :=
  !(b.inBezwaarOfAdministratiefBeroep || b.goedkeuringNodig || b.goedkeuringOfWeigering || b.afdeling3_4 ||
    b.naUitspraakZonderAfdeling3_4 || b.nietTijdig || b.grondslag.staatIn bijlage1)

/-- Een huisverbod staat zonder beperking in bijlage 1, dus daartegen is er geen bezwaar maar rechtstreeks beroep. Voor
een gewone vergunning op grond van een verordening geldt de hoofdregel. -/
example : art7_1_eerstBezwaar { grondslag := { regeling := "Wet tijdelijk huisverbod" } } = false ∧
    art7_1_eerstBezwaar { grondslag := { regeling := "APV" } } = true := by decide

/-- Art. 7:1 lid 2: voor beroep tegen de beslissing op bezwaar geldt wat voor beroep tegen het oorspronkelijke besluit
geldt, ook de aanwijzing van de rechter. Geeft de grondslag die daarbij telt: die van het bestreden besluit. -/
@[artikel "7:1" 2]
def art7_1_lid2_grondslagBeroep (bestredenBesluit : Art7_1_Besluit) : Besluitgrondslag := bestredenBesluit.grondslag

/-- Een bezwaarschrift, voor zover het telt bij een verzoek om rechtstreeks beroep (art. 7:1a). -/
@[artikel "7:1a" 2]
structure Art7_1a_Bezwaarschrift where
  /-- Lid 1: het vraagt om in te stemmen met rechtstreeks beroep bij de bestuursrechter. -/
  verzoekRechtstreeksBeroep : Bool
  kennelijkNietOntvankelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:1a lid 2: het verzoek wordt in ieder geval afgewezen als een ander bezwaarschrift tegen het besluit zo'n
verzoek niet bevat, tenzij dat andere bezwaarschrift kennelijk niet-ontvankelijk is. -/
@[artikel "7:1a" 2]
def art7_1a_lid2_afwijzen (andereBezwaarschriften : List Art7_1a_Bezwaarschrift) : Bool :=
  andereBezwaarschriften.any fun b => !b.verzoekRechtstreeksBeroep && !b.kennelijkNietOntvankelijk

/-- De beslissing op het verzoek om rechtstreeks beroep (art. 7:1a). -/
@[artikel "7:1a"]
structure Art7_1a_Beoordeling where
  /-- Lid 1: het verzoek staat in het bezwaarschrift zelf. -/
  verzoekInBezwaarschrift : Bool
  andereBezwaarschriften : List Art7_1a_Bezwaarschrift := []
  /-- Lid 3: de zaak is geschikt (oordeel). -/
  geschikt : Bool
  /-- Lid 4: redelijkerwijs komen er geen nieuwe bezwaarschriften meer. -/
  geenNieuweBezwarenTeVerwachten : Bool
  deriving DecidableEq, Repr

/-- Art. 7:1a lid 1–4: het bestuursorgaan kan instemmen. Lid 4 sluit het horen van art. 4:7 en 4:8 uit. -/
@[artikel "7:1a" 1, artikel "7:1a" 2, artikel "7:1a" 3, artikel "7:1a" 4]
def Art7_1a_Beoordeling.magInstemmen (b : Art7_1a_Beoordeling) : Bool :=
  b.verzoekInBezwaarschrift && !art7_1a_lid2_afwijzen b.andereBezwaarschriften && b.geschikt &&
    b.geenNieuweBezwarenTeVerwachten

/-- Art. 7:1a lid 5 en 6: na de instemming gaan dit bezwaarschrift en elk later ontvangen bezwaarschrift onverwijld naar
de bevoegde rechter, met vermelding van de datum van ontvangst. -/
@[artikel "7:1a" 5, artikel "7:1a" 6]
def art7_1a_doorzendenVoldaan (ingestemd onverwijldDoorgezonden ontvangstVermeld : Bool) : Bool :=
  !ingestemd || (onverwijldDoorgezonden && ontvangstVermeld)

/-- Art. 7:1a lid 6: wie na de instemming bezwaar maakt zonder zelf om rechtstreeks beroep te vragen, betaalt geen
griffierecht. Hij komt immers ongevraagd bij de rechter terecht. -/
@[artikel "7:1a" 6]
def art7_1a_lid6_griffierecht (naInstemmingOntvangen : Bool) (b : Art7_1a_Bezwaarschrift) : Bool :=
  !naInstemmingOntvangen || b.verzoekRechtstreeksBeroep

/-! ## Afdeling 7.2: horen, beslistermijn en kosten -/

/-- Art. 7:3: gronden om van horen af te zien. -/
@[artikel "7:3"]
structure Hooruitzondering where
  /-- a -/
  kennelijkNietOntvankelijk : Bool := false
  /-- b -/
  kennelijkOngegrond : Bool := false
  /-- c -/
  afgezien : Bool := false
  /-- d -/
  nietTijdigVerklaard : Bool := false
  /-- e, eerste deel: aan het bezwaar wordt volledig tegemoetgekomen. -/
  volledigTegemoet : Bool := false
  /-- e, tweede deel: andere belanghebbenden kunnen daardoor in hun belangen worden geschaad. -/
  anderenGeschaad : Bool := false
  deriving DecidableEq, Repr

@[artikel "7:3"]
def art7_3_magAfzien (u : Hooruitzondering) : Bool :=
  u.kennelijkNietOntvankelijk || u.kennelijkOngegrond || u.afgezien || u.nietTijdigVerklaard ||
    (u.volledigTegemoet && !u.anderenGeschaad)

/-- Art. 7:2 lid 1 met 7:3: moet het bestuursorgaan de belanghebbende laten horen? -/
@[artikel "7:2" 1, artikel "7:3"]
def art7_2_horen (u : Hooruitzondering) : Bool := !art7_3_magAfzien u

/-- Art. 7:10 lid 1 en 3: de laatste dag om te beslissen: zes weken, of twaalf met een adviescommissie, na het einde van
de bezwaartermijn, en zes weken meer bij verdaging. Opschorting en verder uitstel (lid 2 en 4) staan in
`Beslistermijn.uitersteDag`. -/
@[artikel "7:10" 1, artikel "7:10" 3]
def art7_10_uitersteBeslisdag (eindeBezwaartermijn : Dag) (commissie verdaagd : Bool) : Option Dag :=
  AlgemeneTermijnenwet.einddag eindeBezwaartermijn
    (.weken ((if commissie then 12 else 6) + if verdaagd then 6 else 0))

/-- Gronden voor verder uitstel (art. 7:10 lid 4 en 7:24 lid 6). -/
@[artikel "7:10" 4, artikel "7:24" 6]
structure VerderUitstel where
  /-- Tot en met deze dag. -/
  tot : Dag
  /-- a -/
  allenStemmenIn : Bool := false
  /-- b -/
  indienerStemtIn : Bool := false
  anderenGeschaad : Bool := false
  /-- c -/
  nodigVoorProcedurevoorschriften : Bool := false
  deriving DecidableEq, Repr

@[artikel "7:10" 4, artikel "7:24" 6]
def VerderUitstel.toegestaan (u : VerderUitstel) : Bool :=
  u.allenStemmenIn || (u.indienerStemtIn && !u.anderenGeschaad) || u.nodigVoorProcedurevoorschriften

/-- Een herstelverzoek dat de termijn opschort (art. 7:10 lid 2 en 7:24 lid 3). -/
@[artikel "7:10" 2, artikel "7:24" 3]
structure Herstelverzoek where
  verzocht : Dag
  /-- De dag waarop het verzuim is hersteld, of waarop de hersteltermijn ongebruikt is verstreken. -/
  geeindigd : Dag
  deriving DecidableEq, Repr

/-- Art. 7:10 lid 2 en 7:24 lid 3: het aantal dagen opschorting: vanaf de dag na het verzoek tot de dag van herstel, die
zelf weer meetelt. -/
@[artikel "7:10" 2, artikel "7:24" 3]
def Herstelverzoek.dagen (h : Herstelverzoek) : Nat := h.geeindigd - h.verzocht - 1

/-- De beslistermijn in bezwaar of administratief beroep, met alles wat haar kan verlengen. -/
structure Beslistermijn where
  /-- De laatste dag voor het indienen van het bezwaar- of beroepschrift. -/
  eindeIndientermijn : Dag
  /-- De termijn van lid 1 (of art. 7:24 lid 2), in weken. -/
  weken_ : Nat
  /-- De verdaging in weken, en het wettelijke maximum daarvan. -/
  verdaagd : Nat := 0
  maximumVerdaging : Nat
  opschorting : Option Herstelverzoek := none
  uitstel : Option VerderUitstel := none
  deriving DecidableEq, Repr

/-- Art. 7:10 lid 1–4 en 7:24 lid 1–6: de laatste dag om te beslissen. Een termijn van ten hoogste twaalf weken schuift
volgens de Algemene termijnenwet door naar de eerste dag die meetelt; een langere niet. -/
@[artikel "7:10" 1, artikel "7:10" 2, artikel "7:10" 3, artikel "7:10" 4]
def Beslistermijn.uitersteDag (b : Beslistermijn) : Dag :=
  let duur := b.weken_ + min b.verdaagd b.maximumVerdaging
  let nominaal := b.eindeIndientermijn + weken duur + (b.opschorting.map (·.dagen)).getD 0
  let dag := if AlgemeneTermijnenwet.art4_a_uitgeslotenDuur (.weken duur) then nominaal
    else AlgemeneTermijnenwet.verschuif nominaal
  match b.uitstel with
  | some u => if u.toegestaan then max dag u.tot else dag
  | none => dag

/-- Art. 7:10 lid 1 en 3: de termijn in bezwaar. `commissie`: er is een commissie als bedoeld in art. 7:13. -/
@[artikel "7:10" 1, artikel "7:10" 3]
def beslistermijnBezwaar (eindeBezwaartermijn : Dag) (commissie : Bool) (verdaagd : Nat := 0) : Beslistermijn :=
  { eindeIndientermijn := eindeBezwaartermijn, weken_ := if commissie then 12 else 6, verdaagd, maximumVerdaging := 6 }

/-- Bezwaartermijn tot en met 22 maart 2024, geen commissie: beslissen uiterlijk op vrijdag 3 mei. Tien dagen wachten op
ontbrekende gronden maakt daar maandag 13 mei van. -/
example :
    let t := beslistermijnBezwaar (Datum.nr ⟨2024, 3, 22⟩) false
    Kalender.datumVan t.uitersteDag = ⟨2024, 5, 3⟩ ∧
    Kalender.datumVan { t with opschorting := some ⟨Datum.nr ⟨2024, 4, 1⟩, Datum.nr ⟨2024, 4, 12⟩⟩ }.uitersteDag =
      ⟨2024, 5, 13⟩ := by
  set_option maxRecDepth 8000 in decide

/-- Art. 7:10 lid 5 en 7:24 lid 7: opschorting, verdaging en verder uitstel worden schriftelijk aan belanghebbenden
meegedeeld. -/
@[artikel "7:10" 5, artikel "7:24" 7]
def Beslistermijn.mededelingNodig (b : Beslistermijn) : Bool :=
  decide (0 < b.verdaagd) || b.opschorting.isSome || b.uitstel.isSome

/-- Art. 7:15 lid 1 en 7:28 lid 1: bezwaar en administratief beroep zijn gratis. -/
@[artikel "7:15" 1, artikel "7:28" 1]
def art7_15_lid1_recht : Nat := 0

/-- Art. 7:15 lid 2 en 3: kosten van het bezwaar worden alleen vergoed op tijdig verzoek, als zij redelijkerwijs zijn
gemaakt en het besluit wordt herroepen wegens onrechtmatigheid die aan het bestuursorgaan is te wijten. -/
@[artikel "7:15" 2, artikel "7:15" 3]
def art7_15_vergoeden (verzoekVoorBeslissing redelijkerwijs herroepen teWijten : Bool) : Bool :=
  verzoekVoorBeslissing && redelijkerwijs && herroepen && teWijten

vereist BesluitProceskostenBestuursrecht voor art7_15_vergoeden omdat "art. 7:15 lid 4: welke kosten en hoeveel"

/-- Aan wie de kostenvergoeding wordt betaald (art. 7:15 lid 5 en 7:28 lid 3). -/
@[artikel "7:15" 5, artikel "7:28" 3]
inductive Vergoedingsontvanger where
  | belanghebbende
  /-- De rechtsbijstandverlener, die de belanghebbende zoveel mogelijk de eigen bijdrage teruggeeft en de vergoeding
  opgeeft aan de Raad voor rechtsbijstand. -/
  | rechtsbijstandverlener
  deriving DecidableEq, Repr

vereist WetOpDeRechtsbijstand voor Vergoedingsontvanger omdat "art. 7:15 lid 5 en 7:28 lid 3: de toevoeging"

@[artikel "7:15" 5, artikel "7:28" 3]
def art7_15_lid5_betalenAan (toevoeging : Bool) : Vergoedingsontvanger :=
  if toevoeging then .rechtsbijstandverlener else .belanghebbende

end Wetgeving.Awb
