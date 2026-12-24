import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Behandeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.BijzondereBehandeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Griffierecht

/-!
# Awb, titels 8.5 en 8.6: hoger beroep en herziening

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:104, 8:106–8:108, 8:110–8:112, 8:113 lid 2,
8:115–8:119. Art. 8:105 staat in `Bevoegdheid.lean`, art. 8:109 en 8:114 in `Griffierecht.lean`, art. 8:113 lid 1 in
`Uitspraak.lean`. De nummers 8:96–8:103 bestaan niet.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Waartegen (art. 8:104) -/

/-- De beslissingen van de rechtbank en haar voorzieningenrechter die art. 8:104 onderscheidt. -/
@[artikel "8:104"]
inductive Rechtbankbeslissing where
  /-- Lid 1 onder a: de gewone schriftelijke of mondelinge uitspraak (art. 8:66 en 8:67). -/
  | uitspraak
  /-- Lid 1 onder b: de voorzieningenrechter beslist in de hoofdzaak (art. 8:86). -/
  | kortsluiting
  /-- Lid 1 onder c: de uitspraak op een verzoek om schadevergoeding (art. 8:88). -/
  | schadevergoeding
  /-- Lid 2 onder a: zonder zitting afgedaan (art. 8:54). Daartegen is er verzet. -/
  | zonderZitting
  /-- Lid 2 onder b: rechtstreeks beroep ten onrechte (art. 8:54a). -/
  | alsBezwaarBehandelen
  /-- Lid 2 onder c: de uitspraak op verzet (art. 8:55 lid 7). -/
  | verzet
  /-- Lid 2 onder d: de voorlopige voorziening (art. 8:84 lid 1). -/
  | voorlopigeVoorziening
  /-- Lid 2 onder e: kosten na intrekking van een verzoek om voorlopige voorziening. -/
  | kostenNaIntrekkingVoorziening
  /-- Lid 2 onder f: opheffing of wijziging van een voorziening (art. 8:87). -/
  | wijzigingVoorziening
  /-- Lid 3 onder a: een tussenuitspraak (art. 8:80a). -/
  | tussenuitspraak
  /-- Lid 3 onder b: een andere beslissing van de rechtbank. -/
  | andereBeslissing
  /-- Lid 4: de voorlopige voorziening bij een einduitspraak (art. 8:72 lid 5). -/
  | voorzieningBijUitspraak
  deriving DecidableEq, Repr

/-- Of hoger beroep openstaat. -/
inductive HogerBeroepOpen where
  | ja
  /-- Alleen tegelijk met het hoger beroep tegen de einduitspraak. -/
  | alleenMetEinduitspraak
  | nee
  deriving DecidableEq, Repr

/-- Art. 8:104 lid 1–4. -/
@[artikel "8:104" 1, artikel "8:104" 2, artikel "8:104" 3, artikel "8:104" 4]
def Rechtbankbeslissing.hogerBeroep : Rechtbankbeslissing → HogerBeroepOpen
  | .uitspraak | .kortsluiting | .schadevergoeding => .ja
  | .tussenuitspraak | .andereBeslissing => .alleenMetEinduitspraak
  | .zonderZitting | .alsBezwaarBehandelen | .verzet | .voorlopigeVoorziening | .kostenNaIntrekkingVoorziening
  | .wijzigingVoorziening | .voorzieningBijUitspraak => .nee

/-- Art. 8:104 lid 1: hoger beroep kan door een belanghebbende en door het bestuursorgaan. -/
@[artikel "8:104" 1]
def art8_104_kanInstellen (belanghebbende bestuursorgaan : Bool) (b : Rechtbankbeslissing)
    (metEinduitspraak : Bool := false) : Bool :=
  (belanghebbende || bestuursorgaan) &&
    match b.hogerBeroep with | .ja => true | .alleenMetEinduitspraak => metEinduitspraak | .nee => false

/-! ## Schorsing en stukken (art. 8:106 en 8:107) -/

/-- Art. 8:106: de uitspraak werkt nog niet zolang hoger beroep kan of loopt, als het gaat om een besluit van bijlage 2,
art. 9, of om hoger beroep bij een gerechtshof. Niet bij beroep tegen niet tijdig beslissen (lid 2). In andere zaken
heeft hoger beroep geen schorsende werking (art. 6:16 en 6:24). -/
@[artikel "8:106" 1, artikel "8:106" 2]
def art8_106_opgeschort (g : Besluitgrondslag) (naarGerechtshof nietTijdigBeroep : Bool)
    (termijnLooptOfNogNietBeslist : Bool) : Bool :=
  (g.staatIn bijlage2_art9 || naarGerechtshof) && !nietTijdigBeroep && termijnLooptOfNogNietBeslist

/-- Art. 8:107 lid 1 en 2: de griffier van de rechtbank stelt het dossier binnen een week na de mededeling beschikbaar.
-/
@[artikel "8:107" 1, artikel "8:107" 2]
def art8_107_uiterlijk (mededelingOntvangen : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag mededelingOntvangen (.weken 1)

/-- Art. 8:107 lid 3: het proces-verbaal van de zitting gaat alleen op verzoek naar de hogerberoepsrechter. Zijn
griffier geeft het dan ook aan partijen. -/
@[artikel "8:107" 3]
def art8_107_lid3_voldaan (gevraagd binnenTermijn aanPartijen : Bool) : Bool :=
  !gevraagd || (binnenTermijn && aanPartijen)

/-! ## Overeenkomstige toepassing (art. 8:108) -/

/-- Een artikel van titel 8.1–8.3 dat in art. 8:108 een rol speelt. -/
@[artikel "8:108"]
inductive Art8_108_Bepaling where
  /-- Art. 8:1–8:10: toegang, bevoegdheid en de enkelvoudige kamer. -/
  | art8_1_tot_8_10
  | art8_41_lid2
  | art8_74
  /-- Afdeling 8.2.2a en 8.2.7: bestuurlijke lus en tussenuitspraak. -/
  | bestuurlijkeLus
  /-- Afdeling 8.2.4a: niet tijdig handelen. -/
  | nietTijdig
  | art8_28a
  | art8_70
  | art8_72
  /-- Iedere andere bepaling van titel 8.1–8.3. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 8:108 lid 1 en 2: geldt de bepaling in hoger beroep? In een zaak over schadevergoeding vallen er meer af. -/
@[artikel "8:108" 1, artikel "8:108" 2]
def Art8_108_Bepaling.geldt (schadevergoeding : Bool) : Art8_108_Bepaling → Bool
  | .art8_1_tot_8_10 | .art8_41_lid2 | .art8_74 => false
  | .bestuurlijkeLus | .nietTijdig | .art8_28a | .art8_70 | .art8_72 => !schadevergoeding
  | .overig => true

/-- Art. 8:108 lid 3: bij het gerechtshof geldt ook hoofdstuk V van de Algemene wet inzake rijksbelastingen. -/
@[artikel "8:108" 3]
def art8_108_awrGeldt (r : Bestuursrechter) : Bool := r == .gerechtshof

vereist AlgemeneWetInzakeRijksbelastingen voor art8_108_awrGeldt omdat "lid 3: hoofdstuk V"

/-! ## Incidenteel hoger beroep (art. 8:110–8:112) -/

/-- Een incidenteel hoger beroep. -/
@[artikel "8:110"]
structure Incidenteel where
  /-- Lid 1: de indiener had ook zelf hoger beroep kunnen instellen. -/
  hadHogerBeroepKunnenInstellen : Bool
  /-- Lid 2: de dag waarop de gronden van het hoger beroep aan hem zijn verzonden. -/
  grondenVerzonden : Dag
  indiening : Indiening
  /-- Lid 4: het door de rechter verlengde of, bij versnelde behandeling, verkorte einde. -/
  andersBepaald : Option Dag := none
  /-- Art. 8:112 lid 1: ingesteld onder de voorwaarde dat het hoger beroep gegrond is. -/
  voorwaardelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:110 lid 2 en 4: de laatste dag, in de regel zes weken na verzending van de gronden. -/
@[artikel "8:110" 2, artikel "8:110" 4]
def Incidenteel.laatsteDag (i : Incidenteel) : Option Dag :=
  i.andersBepaald <|> AlgemeneTermijnenwet.einddag i.grondenVerzonden (.weken 6)

/-- Art. 8:110 lid 3 en 4: partijen reageren binnen vier weken na verzending van de incidentele gronden. -/
@[artikel "8:110" 3, artikel "8:110" 4]
def art8_110_lid3_uiterlijk (verzonden : Dag) (andersBepaald : Option Dag := none) : Option Dag :=
  uitersteDagZienswijzePartij verzonden andersBepaald

/-- Art. 8:110 lid 5: het griffierecht voor incidenteel hoger beroep, in euro. -/
@[artikel "8:110" 5]
def art8_110_lid5_griffierecht (_g : Griffierechtgroep) : Nat := 0

/-- Hoe het (principale) hoger beroep eindigt. -/
@[artikel "8:111", artikel "8:112"]
inductive Hogerberoepsuitkomst where
  | gegrond
  | ongegrond
  /-- Art. 8:111 lid 1 onder a: te laat ingesteld. -/
  | nietOntvankelijkTermijn
  /-- Onder b: het griffierecht kwam te laat. -/
  | nietOntvankelijkGriffierecht
  /-- Onder c: de indiener mocht geen hoger beroep instellen. -/
  | nietOntvankelijkNietGerechtigd
  /-- Een andere reden, zoals het ontbreken van gronden. -/
  | nietOntvankelijkAnders
  /-- Ingetrokken. `naAanvang`: na de aanvang van de termijn voor incidenteel hoger beroep. -/
  | ingetrokken (naAanvang : Bool)
  deriving DecidableEq, Repr

/-- Art. 8:111: het incidentele hoger beroep overleeft deze uitkomst. Over intrekking vóór de aanvang van de termijn
zegt de wet niets; daaruit is afgeleid dat het incidentele beroep dan wel zijn basis verliest. -/
@[artikel "8:111" 1, artikel "8:111" 2]
def Hogerberoepsuitkomst.incidenteelBlijft : Hogerberoepsuitkomst → Bool
  | .gegrond | .ongegrond | .nietOntvankelijkAnders => true
  | .nietOntvankelijkTermijn | .nietOntvankelijkGriffierecht | .nietOntvankelijkNietGerechtigd => false
  | .ingetrokken naAanvang => naAanvang

/-- Art. 8:110–8:112: moet de rechter het incidentele hoger beroep inhoudelijk behandelen? Een voorwaardelijk beroep
vervalt, tenzij het hoger beroep gegrond is. -/
@[artikel "8:110" 1, artikel "8:110" 2, artikel "8:111" 1, artikel "8:112" 1, artikel "8:112" 2]
def Incidenteel.behandelen (i : Incidenteel) (u : Hogerberoepsuitkomst) : Bool :=
  i.hadHogerBeroepKunnenInstellen && (i.laatsteDag.any fun d => art6_9_tijdig d i.indiening) && u.incidenteelBlijft &&
    (!i.voorwaardelijk || u == .gegrond)

/-- Een voorwaardelijk beroep overleeft een ongegrond of ingetrokken hoger beroep nooit. -/
theorem Incidenteel.voorwaardelijkVervalt (i : Incidenteel) (h : i.voorwaardelijk = true) (u : Hogerberoepsuitkomst)
    (hu : u ≠ .gegrond) : i.behandelen u = false := by
  simp [Incidenteel.behandelen, h, hu]

/-- Art. 8:112 lid 2, slot: bij intrekking hoort de indiener van de griffier dat zijn beroep is vervallen. -/
@[artikel "8:112" 2]
def Incidenteel.griffierMeldt (i : Incidenteel) (u : Hogerberoepsuitkomst) : Bool :=
  i.voorwaardelijk && match u with | .ingetrokken _ => true | _ => false

/-! ## Afdoening (art. 8:113 lid 2 en 8:115–8:118) -/

/-- Art. 8:113 lid 2: moet het bestuursorgaan een nieuw besluit nemen, dan kan de hogerberoepsrechter bepalen dat beroep
daartegen alleen bij hem kan. De uitkomst is het laatste argument van `art8_6_bevoegd`. -/
@[artikel "8:113" 2]
def art8_113_lid2_voorbehouden (nieuwBesluitNodig bepaald : Bool) (r : Bestuursrechter) : Option Bestuursrechter :=
  if nieuwBesluitNodig && bepaald then some r else none

/-- Met zo'n voorbehoud gaat het nieuwe beroep de rechtbank voorbij. -/
theorem art8_113_lid2_overslaan (g : Besluitgrondslag) (a : Option Bestuursrechter) (r : Bestuursrechter) :
    art8_6_bevoegd g a (art8_113_lid2_voorbehouden true true r) = r := rfl

/-- Wat de hogerberoepsrechter na vernietiging met de zaak doet (art. 8:115 en 8:116). -/
@[artikel "8:115", artikel "8:116"]
inductive Terugwijzing where
  | naarRechtbank
  | zelfAfdoen
  deriving DecidableEq, Repr

/-- Art. 8:115 lid 1 en 8:116. `tenOnrechteNietInhoudelijk`: de rechtbank verklaarde zich ten onrechte onbevoegd of het
beroep ten onrechte niet-ontvankelijk (onder a). `andereReden`: de zaak moet om andere redenen opnieuw (onder b).
`geenNadereBehandeling`: de zaak behoeft geen nadere behandeling door de rechtbank; dat helpt alleen in geval a. -/
@[artikel "8:115" 1, artikel "8:116"]
def terugwijzing (tenOnrechteNietInhoudelijk andereReden geenNadereBehandeling : Bool) : Terugwijzing :=
  if andereReden || (tenOnrechteNietInhoudelijk && !geenNadereBehandeling) then .naarRechtbank else .zelfAfdoen

/-- Art. 8:115 lid 2: bij terugwijzing gaan de stukken en een afschrift zo spoedig mogelijk naar de rechtbank. -/
@[artikel "8:115" 2]
def art8_115_lid2_voldaan (t : Terugwijzing) (stukkenGezonden : Bool) : Bool := t == .zelfAfdoen || stukkenGezonden

/-- Art. 8:117: heeft de verkeerde rechtbank geoordeeld, dan kan de uitspraak toch als bevoegd gedaan worden aangemerkt.
Anders moet de hogerberoepsrechter haar vernietigen. -/
@[artikel "8:117"]
def art8_117_blijftGeldig (bevoegdeRechtbank aangemerkt : Bool) : Bool := bevoegdeRechtbank || aangemerkt

/-- Een verzoek om proceskosten na intrekking van het hoger beroep door het bestuursorgaan (art. 8:118). -/
@[artikel "8:118"]
structure KostenverzoekHogerBeroep where
  ingetrokkenDoorBestuursorgaan : Bool
  /-- Het hoger beroep is mondeling ingetrokken, terwijl de partij erbij was. -/
  mondelingIngetrokkenInAanwezigheid : Bool
  /-- Het verzoek is mondeling en tegelijk met die intrekking gedaan. -/
  meteenMondelingGevraagd : Bool := false
  /-- Het verzoek is schriftelijk en binnen de termijn van art. 6:7 gedaan. -/
  schriftelijkOpTijd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:118 lid 1–3: het bestuursorgaan kan in de kosten worden veroordeeld. De wet eist niet dat het tegemoetkwam,
anders dan art. 8:75a. Lid 4 verklaart art. 8:75a lid 2 en 3 over de behandeling van toepassing. Voor een partij die bij
een mondelinge intrekking niet aanwezig was, is hier een schriftelijk verzoek toegestaan; lid 2 en 3 regelen dat geval
niet. -/
@[artikel "8:118" 1, artikel "8:118" 2, artikel "8:118" 3, artikel "8:118" 4]
def KostenverzoekHogerBeroep.kanVeroordelen (k : KostenverzoekHogerBeroep) : Bool :=
  k.ingetrokkenDoorBestuursorgaan &&
    if k.mondelingIngetrokkenInAanwezigheid then k.meteenMondelingGevraagd else k.schriftelijkOpTijd

/-! ## Herziening (art. 8:119) -/

/-- Een feit of omstandigheid waarop een verzoek om herziening steunt (art. 8:119 lid 1). -/
@[artikel "8:119" 1]
structure Novum where
  /-- a: het vond plaats vóór de uitspraak. -/
  voorUitspraak : Bool
  /-- b: de verzoeker kende het toen niet en kon het redelijkerwijs niet kennen. -/
  onbekendEnNietTeKennen : Bool
  /-- c: het had tot een andere uitspraak kunnen leiden. -/
  kanAndereUitspraakGeven : Bool
  deriving DecidableEq, Repr

/-- Art. 8:119 lid 1: de rechter kan de onherroepelijke uitspraak herzien, alleen op verzoek van een partij. -/
@[artikel "8:119" 1]
def art8_119_kanHerzien (verzoekVanPartij onherroepelijk : Bool) (n : Novum) : Bool :=
  verzoekVanPartij && onherroepelijk && n.voorUitspraak && n.onbekendEnNietTeKennen && n.kanAndereUitspraakGeven

/-- Een feit van na de uitspraak kan nooit tot herziening leiden. -/
theorem art8_119_nieuwFeit (p o : Bool) (n : Novum) (h : n.voorUitspraak = false) :
    art8_119_kanHerzien p o n = false := by
  simp [art8_119_kanHerzien, h]

/-- Art. 8:119 lid 2: afdeling 8.1.1, art. 8:13, 8:41 lid 2 en 8:109 gelden niet bij herziening; de rest van hoofdstuk 6
en van titel 8.1, 8.2, 8.3 en 8.5 voor zover nodig overeenkomstig. -/
@[artikel "8:119" 2]
def art8_119_lid2_uitgezonderd : List String := ["afdeling 8.1.1", "8:13", "8:41 lid 2", "8:109"]

/-- Art. 8:119 lid 3 en 4: het griffierecht, in euro: het tarief van toen het verzoek kwam, voor beroep of hoger beroep.
Wordt de uitspraak herzien, dan krijgt de indiener het terug. -/
@[artikel "8:119" 3, artikel "8:119" 4]
def art8_119_griffierecht (hogerBeroep herzien : Bool) (g : Griffierechtgroep) : Nat :=
  if herzien then 0 else if hogerBeroep then art8_109_griffierecht g else art8_41_lid2_griffierecht g

end Wetgeving.Awb
