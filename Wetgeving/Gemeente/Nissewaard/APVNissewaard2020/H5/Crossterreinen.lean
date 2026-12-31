import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Definities
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H02.Zorgplicht
import Wetgeving.Rijk.BesluitGeluidproduktieSportmotoren.H01.Sportmotoren
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Omgevingswet
import Wetgeving.Rijk.RegelingOptischeEnGeluidssignalen2009.H01.Hulpverleningsdiensten
import Wetgeving.Rijk.Zondagswet.H01.Kalender
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Stiltegebieden

/-!
# Crossterreinen en verkeer in natuurgebieden (5:32–5:33)

De regelingen waarvoor de APV wijkt (5:32 lid 3, 5:33 lid 3 en lid 4 onder b) beslissen zelf, uit de
feiten, of zij voorzien. Voor de terreinen die het college kan aanwijzen (5:32 lid 2, 5:33 lid 2) is
geen besluit gevonden; de besluiten zijn daarom een parameter (`Aanwijzingsbesluit`).
-/

namespace Wetgeving.APVNissewaard2020.H5

/-- APV 5:32 lid 1. De rit is een training of proef ter voorbereiding van een wedstrijd. -/
inductive Crosshandeling where
  | wedstrijdHouden | wedstrijdDoenHouden | wedstrijdDeelnemen
  | ritHouden | ritDoenHouden | ritDeelnemen | voertuigMetKennelijkDoelAanwezig
  deriving DecidableEq, Repr

/-- APV 5:32 lid 2 onder a–c. -/
inductive Crossbelang where
  | overlastVoorkomenOfBeperken | uiterlijkAanzien | andereMilieuwaarden
  | veiligheidDeelnemers | veiligheidPubliek
  deriving DecidableEq, Repr

/-- APV 5:32 lid 2. Het college kan voor een aangewezen terrein regels stellen voor de
genoemde belangen. -/
@[artikel "5:32" 2]
def art5_32_lid2_magRegelen (orgaan : Bestuursorgaan) (besluiten : List Aanwijzingsbesluit)
    (terrein : Locatie) (dag : Dag) (_belang : Crossbelang) : Bool :=
  orgaan == .college && aangewezenOp besluiten terrein dag

/-- APV 5:32: de feiten. Het voertuig komt uit de gegevens die het Besluit geluidproduktie
sportmotoren nodig heeft; dezelfde kenmerken bepalen of het een motorvoertuig of bromfiets is. -/
@[artikel "5:32"]
structure Art5_32_Situatie where
  /-- De plaats, voor de vraag of het een weg is, en haar aanduiding in een aanwijzingsbesluit. -/
  terrein : H1.Plaats := {}
  locatie : Locatie
  dag : Dag
  /-- Minuten na middernacht. -/
  minuut : Nat
  handeling : Option Crosshandeling
  /-- Voertuig, met kenteken en bestemming voor de motorsport. -/
  voertuig : Wetgeving.BesluitGeluidproduktieSportmotoren.Voertuig
  /-- APV 1:1: een kleine wagen (telt voor dit artikel niet). -/
  kleineWagen : Bool := false
  /-- Art. 3.304 Bal: de exploitatie van het terrein voor motorsport; `none`: niemand exploiteert
  het. Wat er verder op het terrein gebeurt (vee, een zwembad) raakt het crossen niet. -/
  motorsport : Option Wetgeving.BesluitActiviteitenLeefomgeving.Art3_304_Feiten := none
  /-- Zondagswet art. 3: de grootste afstand in meters waarop het geluid hoorbaar is. -/
  hoorbaarTotMeter : Nat := 0
  /-- Zondagswet art. 4: de rit of wedstrijd is een openbare vermakelijkheid in de gewone betekenis
  (een feit: de wet omschrijft het begrip niet), met de kenmerken waarop de AMvB van art. 4 lid 4
  haar kan uitzonderen. -/
  vermakelijkheid : Option Wetgeving.BesluitArt4Lid4Zondagswet.Bijeenkomst := none
  /-- Zondagswet art. 4 lid 2: de looptijd van elke verordening waarin de raad deze vermakelijkheid
  ook na 13 uur verbiedt. Voor Nissewaard is er geen gevonden; `[]` betekent dat er geen is. -/
  verordeningenNa13 : List Wetgeving.Looptijd

/-- Het vervoermiddel in de termen van APV 1:1. -/
def Art5_32_Situatie.vervoermiddel (s : Art5_32_Situatie) : H1.Vervoermiddel :=
  { rvv := s.voertuig.rvv, kleineWagen := s.kleineWagen }

/-- Een sportmotor wordt gebruikt als ermee gereden wordt; wie hem alleen aanwezig heeft met het
kennelijke doel van een rit, gebruikt hem (nog) niet. Wie een ander laat rijden, betrekt wel een
situatie waarin gereden wordt. -/
def Crosshandeling.gebruiktVoertuig : Crosshandeling → Bool
  | .voertuigMetKennelijkDoelAanwezig => false
  | _ => true

/-- APV 5:32 lid 3, "afdeling 3.9 van het Besluit activiteiten leefomgeving": alleen de motorsport
van art. 3.304, niet de andere activiteiten uit die afdeling. -/
@[artikel "5:32" 3]
def art5_32_lid3_afdeling3_9 (s : Art5_32_Situatie) : Bool :=
  Wetgeving.BesluitActiviteitenLeefomgeving.afd3_9_voorziet { motorsport := s.motorsport }

/-- APV 5:32 lid 3, "de Omgevingswet", in de **ruime lezing**: ook de regels krachtens die wet
tellen, dus het hele Bal en het omgevingsplan. `a` zijn de feiten voor het omgevingsplan.

Het model volgt deze lezing niet. Lid 3 zegt "door de Omgevingswet" en niet "bij of krachtens", en
noemt afdeling 3.9 Bal apart. Letterlijk telt dus alleen de wet zelf. Die regelt crossen niet;
haar algemene zorgplicht (art. 1.6 en 1.7) telt nergens in dit model als "voorzien" (zie
`Samenloop/Omgevingswet.lean`). -/
@[artikel "5:32" 3]
def art5_32_lid3_omgevingswet_ruim (s : Art5_32_Situatie)
    (a : Wetgeving.InvoeringsbesluitOmgevingswet.Activiteitfeiten) : Bool :=
  Samenloop.apv5_32_voorziet Samenloop.kapstokTelt
    { a with mba := { motorsport := s.motorsport } }

/-- APV 5:32 lid 3 met Zondagswet art. 3 en 4: de Zondagswet voorziet in de crossrit of
-wedstrijd als het geluid op zondag op meer dan 200 meter hoorbaar is, of als het een openbare
vermakelijkheid is die art. 4 regelt (voor 13 uur, of later als de raad haar heeft verboden). -/
@[artikel "5:32" 3]
def art5_32_lid3_zondagswet (s : Art5_32_Situatie) : Bool :=
  let t := Wetgeving.Zondagswet.Tijdstip.op s.dag s.minuut
  Wetgeving.Zondagswet.art3_voorziet { tijdstip := t, hoorbaarTotMeter := s.hoorbaarTotMeter } ||
    Wetgeving.Zondagswet.art4_voorziet
      { tijdstip := t
        openbareVermakelijkheid :=
          Wetgeving.Zondagswet.art4_lid4_openbareVermakelijkheid s.vermakelijkheid
        verbodNa13BijVerordening :=
          s.verordeningenNa13.any (·.geldtOp (Wetgeving.Kalender.datumVan s.dag)) }

/-- APV 5:32 lid 3, "het Besluit geluidproduktie sportmotoren": er wordt een sportmotor gebruikt. -/
@[artikel "5:32" 3]
def art5_32_lid3_sportmotoren (s : Art5_32_Situatie) : Bool :=
  Wetgeving.BesluitGeluidproduktieSportmotoren.art2_voorziet
    { voertuig := s.voertuig, gebruik := s.handeling.any Crosshandeling.gebruiktVoertuig }

/-- APV 5:32 lid 3, letterlijk gelezen. De Omgevingswet zelf staat er niet bij, omdat zij niets over
crossen regelt (zie `art5_32_lid3_omgevingswet_ruim`). -/
@[artikel "5:32" 3]
def art5_32_lid3_uitgezonderd (s : Art5_32_Situatie) : Bool :=
  art5_32_lid3_afdeling3_9 s || art5_32_lid3_zondagswet s || art5_32_lid3_sportmotoren s

/-- APV 5:32 leden 1–3. -/
@[artikel "5:32"]
def art5_32_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_32_Situatie) : Bool :=
  !decide (H1.art1_1_weg s.terrein) &&
    (decide (H1.art1_1_motorvoertuig s.vervoermiddel) ||
      decide (H1.art1_1_bromfiets s.vervoermiddel)) &&
    s.handeling.isSome && !aangewezenOp besluiten s.locatie s.dag && !art5_32_lid3_uitgezonderd s

/-- In de ruime lezing voegt de afzonderlijke vermelding van afdeling 3.9 Bal niets toe. Ook dat
pleit voor de letterlijke lezing. -/
theorem art5_32_lid3_afdeling3_9_overbodig (s : Art5_32_Situatie)
    (a : Wetgeving.InvoeringsbesluitOmgevingswet.Activiteitfeiten)
    (h : art5_32_lid3_afdeling3_9 s = true) : art5_32_lid3_omgevingswet_ruim s a = true := by
  simp only [art5_32_lid3_afdeling3_9] at h
  simp [art5_32_lid3_omgevingswet_ruim, Samenloop.apv5_32_voorziet, h]

/-- **Wat er van het verbod overblijft.** Met een crossmotor zonder kenteken is rijden nooit een
overtreding van 5:32: het Besluit geluidproduktie sportmotoren voorziet dan altijd. -/
theorem art5_32_crossmotor_zonder_kenteken (b : List Aanwijzingsbesluit) (s : Art5_32_Situatie)
    (hv : Wetgeving.BesluitGeluidproduktieSportmotoren.art1_sportmotor s.voertuig = true)
    (hh : s.handeling.any Crosshandeling.gebruiktVoertuig = true) :
    art5_32_overtreding b s = false := by
  simp [art5_32_overtreding, art5_32_lid3_uitgezonderd, art5_32_lid3_sportmotoren,
    Wetgeving.BesluitGeluidproduktieSportmotoren.art2_voorziet, hv, hh]

/-- Een training met een crossmotor **met** kenteken op een weiland, op vrijdag 9 februari 2024 om
12.00 uur, hoorbaar tot 300 meter. -/
@[artikel "5:32"]
def art5_32_voorbeeldWeiland : Art5_32_Situatie :=
  { locatie := "weiland", dag := voorbeelddag.nr, minuut := hm 12 0
    handeling := some .ritHouden, hoorbaarTotMeter := 300, verordeningenNa13 := []
    voertuig :=
      { Wetgeving.BesluitGeluidproduktieSportmotoren.voorbeeldCrossmotor with kenteken := true } }

/-- Iemand exploiteert het terrein voor de motorsport (art. 3.304 Bal). -/
def motorsportterrein : Wetgeving.BesluitActiviteitenLeefomgeving.Art3_304_Feiten :=
  { exploiteertTerreinOfGebouw := true, sportenOfRecreerenGemotoriseerd := true }

/-- Geen van de regelingen voorziet: het verbod geldt. Zonder kenteken, op zondag 11 februari of op
een geëxploiteerd motorsportterrein wijkt het. Alleen aanwezig zijn met de kentekenloze motor
blijft verboden. -/
theorem art5_32_wanneerVerboden :
    let s := art5_32_voorbeeldWeiland
    let zonderKenteken := { s with
      voertuig := Wetgeving.BesluitGeluidproduktieSportmotoren.voorbeeldCrossmotor }
    art5_32_overtreding [] s = true ∧
    art5_32_overtreding [] zonderKenteken = false ∧
    art5_32_overtreding []
      { zonderKenteken with handeling := some .voertuigMetKennelijkDoelAanwezig } = true ∧
    art5_32_overtreding [] { s with dag := s.dag + 2 } = false ∧
    art5_32_overtreding [] { s with motorsport := some motorsportterrein } = false := by
  decide +kernel

/-- De lezingen verschillen op een open terrein dat niemand exploiteert: ruim gelezen voorziet het
omgevingsplan in het geluid en wijkt 5:32, letterlijk gelezen blijft het verbod gelden. -/
example :
    art5_32_lid3_omgevingswet_ruim art5_32_voorbeeldWeiland
      { plaats := .openErfOfTerrein, milieubelastend := true } = true ∧
    art5_32_lid3_uitgezonderd art5_32_voorbeeldWeiland = false := by decide +kernel

/-- Een crosswedstrijd als openbare vermakelijkheid, zondagmiddag om 14.00 uur en op meer dan 200
meter niet hoorbaar: de Zondagswet voorziet alleen als een geldende verordening haar dan verbiedt.
-/
example :
    let s := { art5_32_voorbeeldWeiland with
      dag := voorbeelddag.nr + 2, minuut := hm 14 0, hoorbaarTotMeter := 100
      vermakelijkheid := some {} }
    art5_32_lid3_zondagswet s = false ∧
    art5_32_lid3_zondagswet { s with verordeningenNa13 := [⟨⟨2020, 1, 1⟩, none⟩] } = true ∧
    art5_32_lid3_zondagswet { s with verordeningenNa13 := [⟨⟨2024, 3, 1⟩, none⟩] } = false := by
  decide +kernel

/-- Op zondagochtend voorziet de Zondagswet in de wedstrijd als vermakelijkheid. De AMvB zondert
haar alleen uit als zij in een besloten ruimte is en verheffing van het publiek ten doel heeft. -/
example :
    let s := { art5_32_voorbeeldWeiland with
      dag := voorbeelddag.nr + 2, minuut := hm 11 0, hoorbaarTotMeter := 100
      vermakelijkheid := some {} }
    art5_32_lid3_zondagswet s = true ∧
    art5_32_lid3_zondagswet
      { s with vermakelijkheid := some ⟨.andereOpenbareBijeenkomst, true, false⟩ } = true ∧
    art5_32_lid3_zondagswet
      { s with vermakelijkheid := some ⟨.andereOpenbareBijeenkomst, true, true⟩ } = false := by
  decide +kernel

/-- Een aanwijzing van het college zet het verbod opzij zolang zij geldt. -/
example :
    let b : Aanwijzingsbesluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["weiland"] }
    art5_32_overtreding [b] art5_32_voorbeeldWeiland = false := by decide +kernel

/-- APV 5:33 lid 1. Het terrein is toegankelijk voor het publiek of beschikbaar voor recreatie
zoals gespecificeerd in het lid. -/
inductive Natuurterrein where
  | toegankelijkNatuurgebied | toegankelijkPark | toegankelijkPlantsoen | recreatieterrein
  deriving DecidableEq, Repr

/-- APV 5:33 leden 1 en 3. De kwalificatie van het voertuig volgt het
verkeersrecht; of het een fiets is, staat bij de Wvw-kenmerken. -/
inductive Natuurvervoer where
  | voertuig (v : H1.Vervoermiddel)
  | paard

/-- APV 5:33 lid 1. -/
@[artikel "5:33" 1]
def art5_33_lid1_vervoermiddel : Natuurvervoer → Bool
  | .paard => true
  | .voertuig v =>
      decide (H1.art1_1_motorvoertuig v) || decide (H1.art1_1_bromfiets v) || v.rvv.wvw.fiets

/-- APV 5:33 lid 2 onder a–c. -/
inductive Natuurbelang where
  | overlastVoorkomen | natuurwaarden | milieuwaarden | veiligheidPubliek
  deriving DecidableEq, Repr

/-- APV 5:33 lid 2. Nadere gebruiksregels op een aangewezen terrein. -/
@[artikel "5:33" 2]
def art5_33_lid2_magRegelen (orgaan : Bestuursorgaan) (besluiten : List Aanwijzingsbesluit)
    (terrein : Locatie) (dag : Dag) (_belang : Natuurbelang) : Bool :=
  orgaan == .college && aangewezenOp besluiten terrein dag

/-- Een recht van een persoon op een perceel; `binnenTerrein`: het perceel ligt binnen het
natuurgebied, park, plantsoen of recreatieterrein (een feit van ligging). -/
structure Perceelsrecht where
  recht : Wetgeving.BurgerlijkWetboek.Recht
  perceel : Wetgeving.BurgerlijkWetboek.Object := { grond := true }
  binnenTerrein : Bool
  deriving DecidableEq, Repr

/-- APV 5:33 lid 3 onder d met het BW: de zakelijk gerechtigde, huurder of pachter van een perceel
binnen het terrein. -/
def Perceelsrecht.gerechtigde (p : Perceelsrecht) : Bool :=
  p.binnenTerrein &&
    Wetgeving.BurgerlijkWetboek.zakelijkGerechtigdeHuurderOfPachter p.recht p.perceel

/-- APV 5:33 lid 3: waarvoor het voertuig, de fiets of het paard wordt gebruikt. Of het gebruik
werkelijk daarvoor is, is een feit. -/
@[artikel "5:33" 3]
inductive Art5_33_Gebruik where
  | politie | brandweer | geneeskundigeHulpverlening
  /-- Onder a: een andere hulpverleningsdienst. -/
  | andereDienst (d : Wetgeving.RegelingOptischeEnGeluidssignalen2009.Dienst)
  | beheer | onderhoud | exploitatie | wettelijkVerplichtWerk
  /-- Onder d. -/
  | gerechtigde (p : Perceelsrecht)
  /-- Onder e: bezoek aan of verzorging van iemand die het genoemde recht heeft. -/
  | bezoekOfVerzorging (vanWie : Perceelsrecht)
  | overig
  deriving DecidableEq, Repr

/-- APV 5:33 lid 3 onder a, gelezen met art. 29 lid 1 RVV 1990: de dienst waarvoor het gebruik
plaatsvindt. De aanwijzing van andere diensten staat in de Regeling optische en geluidssignalen
2009. Interpretatiekeuze: "geneeskundige hulpverlening" (APV) is de "spoedeisende medische
hulpverlening" van het RVV. Letterlijk is de APV ruimer (ook niet-spoedeisende zorg). -/
@[artikel "5:33" 3]
def art5_33_lid3a_dienst : Art5_33_Gebruik → Option Wetgeving.RVV1990.Art29_Dienst
  | .politie => some .politie
  | .brandweer => some .brandweer
  | .geneeskundigeHulpverlening => some .spoedeisendeMedischeHulpverlening
  | .andereDienst d => some (Wetgeving.RegelingOptischeEnGeluidssignalen2009.art29_dienst d)
  | _ => none

/-- APV 5:33 lid 3 onder a–e: het gebruik is uitgezonderd. -/
@[artikel "5:33" 3]
def art5_33_lid3_uitgezonderd (g : Art5_33_Gebruik) : Bool :=
  (art5_33_lid3a_dienst g).any Wetgeving.RVV1990.art29_lid1_dienst ||
    match g with
    | .beheer | .onderhoud | .exploitatie | .wettelijkVerplichtWerk => true
    | .gerechtigde p | .bezoekOfVerzorging p => p.gerechtigde
    | _ => false

/-- De DCMR en een weginspecteur van Rijkswaterstaat mogen het park in; een niet aangewezen
beveiliger niet. -/
example : art5_33_lid3_uitgezonderd (.andereDienst .dcmrMilieudienstRijnmond) = true ∧
    art5_33_lid3_uitgezonderd (.andereDienst .rijkswaterstaat) = true ∧
    art5_33_lid3_uitgezonderd (.andereDienst .overig) = false := by decide

/-- De pachter van een perceel in het gebied valt onder d, wie het perceel leent (bruikleen) niet.
Een perceel buiten het gebied helpt niet. -/
example :
    let mag (p : Perceelsrecht) := art5_33_lid3_uitgezonderd (.gerechtigde p)
    mag { recht := .pacht, binnenTerrein := true } = true ∧
    mag { recht := .bruikleen, binnenTerrein := true } = false ∧
    mag { recht := .pacht, binnenTerrein := false } = false := by
  decide

/-- De bron van geluid in de termen van de Zuid-Hollandse Omgevingsverordening. -/
def Natuurvervoer.geluidsbron :
    Natuurvervoer → Wetgeving.ZuidHollandseOmgevingsverordening.Geluidsbron
  | .paard => .menselijkeEnergie
  | .voertuig v =>
      if Wetgeving.Wegenverkeerswet1994.art1_lid1_c_motorrijtuig v.rvv.wvw then .motorrijtuig
      else .menselijkeEnergie

/-- APV 5:33 lid 4 onder b: het vervoermiddel is een motorrijtuig dat de provinciale verordening als
"toestel" aanwijst. Een paard is geen motorrijtuig. -/
@[artikel "5:33" 4]
def art5_33_lid4b_toestel (v : Natuurvervoer) : Bool :=
  v.geluidsbron == .motorrijtuig &&
    Wetgeving.ZuidHollandseOmgevingsverordening.art1_1_toestel v.geluidsbron

/-- **De uitzondering van lid 4 onder b is leeg.** De verordening omschrijft "toestel" zo dat
motorrijtuigen er juist niet onder vallen (zij regelt die apart, in art. 3.16). -/
theorem art5_33_lid4b_leeg (v : Natuurvervoer) : art5_33_lid4b_toestel v = false := by
  unfold art5_33_lid4b_toestel
  cases h : v.geluidsbron <;>
    simp [Wetgeving.ZuidHollandseOmgevingsverordening.art1_1_toestel]

/-- APV 5:33 lid 5. -/
@[artikel "5:33" 5]
def art5_33_lid5_ontheffingsorgaan : Bestuursorgaan := .college

/-- APV 5:33 leden 1–5. -/
@[artikel "5:33"]
structure Art5_33_Situatie where
  terrein : Option Natuurterrein
  /-- De kenmerken van de plek zelf, voor lid 4 onder a (weg). -/
  plaats : H1.Plaats := {}
  /-- De aanduiding van het terrein in een aanwijzingsbesluit (lid 2). -/
  locatie : Locatie
  dag : Dag
  rijdtOfBevindtZich : Bool := true
  vervoer : Natuurvervoer
  gebruik : Art5_33_Gebruik := .overig
  /-- Binnen een stiltegebied. De ligging staat op de kaart bij art. 2.1 van de provinciale
  verordening en is een feit. -/
  inStiltegebied : Bool := false
  ontheffing : Bool := false

/-- APV 5:33 leden 1–5. -/
@[artikel "5:33"]
def art5_33_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_33_Situatie) : Bool :=
  s.terrein.isSome && s.rijdtOfBevindtZich && art5_33_lid1_vervoermiddel s.vervoer &&
    !aangewezenOp besluiten s.locatie s.dag && !art5_33_lid3_uitgezonderd s.gebruik &&
    !decide (H1.art1_1_weg s.plaats) &&
    !(s.inStiltegebied && art5_33_lid4b_toestel s.vervoer) && !s.ontheffing

/-- Gevolg van `art5_33_lid4b_leeg`: de ligging in een stiltegebied maakt voor 5:33 niet uit. -/
theorem art5_33_stiltegebied_onbelangrijk (b : List Aanwijzingsbesluit) (s : Art5_33_Situatie) :
    art5_33_overtreding b { s with inStiltegebied := true } =
      art5_33_overtreding b { s with inStiltegebied := false } := by
  simp [art5_33_overtreding, art5_33_lid4b_leeg]

/-- Een ruiter in een park, op bezoek bij de huurder van een perceel in dat park, mag er rijden; een
andere ruiter niet, tenzij het college het terrein heeft aangewezen. -/
example :
    let ruiter : Art5_33_Situatie :=
      { terrein := some .toegankelijkPark, locatie := "park", dag := voorbeelddag.nr
        vervoer := .paard }
    let b : Aanwijzingsbesluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["park"] }
    art5_33_overtreding [] ruiter = true ∧
    art5_33_overtreding []
      { ruiter with gebruik := .bezoekOfVerzorging { recht := .huur, binnenTerrein := true } } =
        false ∧
    art5_33_overtreding [b] ruiter = false := by decide +kernel

end Wetgeving.APVNissewaard2020.H5
