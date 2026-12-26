import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04.Overleg

/-!
# Wet op de ondernemingsraden, art. 27–29: instemming en verdere taken

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

Anders dan bij advies kan de ondernemer hier niet doorzetten: hij heeft de instemming van de raad nodig, of de toestemming van de kantonrechter.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open BurgerlijkWetboek (Geldigheid)

/-! ## Waarvoor instemming nodig is (art. 27 lid 1, 3 en 7) -/

/-- De regelingen waarvoor instemming nodig is (art. 27 lid 1). -/
@[artikel "27" 1]
inductive Instemmingsonderwerp where
  /-- a: regelingen op grond van een pensioenovereenkomst, een winstdelings- of spaarregeling. `pensioen`: het gaat om pensioen. -/
  | pensioenWinstOfSpaar (pensioen : Bool)
  /-- b: een arbeids- en rusttijdenregeling. -/
  | arbeidsEnRusttijden
  /-- b: een vakantieregeling. -/
  | vakantie
  /-- c -/
  | beloningOfFunctiewaardering
  /-- d: arbeidsomstandigheden, ziekteverzuim of re-integratie. -/
  | arbeidsomstandigheden
  /-- e -/
  | aanstellingOntslagBevordering
  /-- f -/
  | personeelsopleiding
  /-- g -/
  | personeelsbeoordeling
  /-- h -/
  | bedrijfsmaatschappelijkWerk
  /-- i -/
  | werkoverleg
  /-- j -/
  | klachten
  /-- k -/
  | persoonsgegevens
  /-- l: voorzieningen om aanwezigheid, gedrag of prestaties waar te nemen of te controleren; geschiktheid daarvoor is genoeg. -/
  | personeelsvolgsysteem
  /-- m: de procedure voor klokkenluiders. -/
  | meldingMisstand
  deriving DecidableEq, Repr

vereist WetBeschermingKlokkenluiders art "2" lid 1 voor Instemmingsonderwerp omdat "art. 27 lid 1 onder m: de meldprocedure"
vereist Pensioenwet art "1" voor Instemmingsonderwerp omdat "art. 27 lid 3 en 7: bedrijfstakpensioenfonds, uitvoeringsovereenkomst en uitvoeringsreglement"
vereist Pensioenwet art "23" lid 1 voor Instemmingsonderwerp omdat "art. 27 lid 7: de keuze van een pensioenuitvoerder"

@[artikel "27" 1]
def Instemmingsonderwerp.alle : List Instemmingsonderwerp :=
  [.pensioenWinstOfSpaar true, .pensioenWinstOfSpaar false, .arbeidsEnRusttijden, .vakantie, .beloningOfFunctiewaardering, .arbeidsomstandigheden,
    .aanstellingOntslagBevordering, .personeelsopleiding, .personeelsbeoordeling, .bedrijfsmaatschappelijkWerk, .werkoverleg, .klachten, .persoonsgegevens,
    .personeelsvolgsysteem, .meldingMisstand]

theorem Instemmingsonderwerp.mem_alle (o : Instemmingsonderwerp) : o ∈ alle := by cases o with
  | pensioenWinstOfSpaar p => cases p <;> decide
  | _ => decide

/-- Wat een voorgenomen besluit over een regeling is (art. 27 lid 1, aanhef en slot, en lid 3). -/
@[artikel "27" 1, artikel "27" 3]
structure Regelingsbesluit where
  onderwerp : Instemmingsonderwerp
  /-- Lid 1, slot: het gaat over iedereen of over een groep, niet over één persoon. -/
  allenOfGroep : Bool := true
  /-- Lid 3: het onderwerp is voor de onderneming al inhoudelijk geregeld in een cao of een publiekrechtelijke regeling. -/
  inhoudelijkInCao : Bool := false
  /-- Lid 3: verplichte deelneming in een bedrijfstakpensioenfonds. -/
  verplichtBedrijfstakpensioenfonds : Bool := false
  deriving DecidableEq, Repr

/-- Art. 27 lid 1 en 3: instemming is nodig. Een verplicht bedrijfstakpensioenfonds haalt alleen onderwerp a weg; leeskeuze: van a alleen het pensioen, niet
de winstdeling, want daarvan "is sprake" in zo'n fonds niet. -/
@[artikel "27" 1, artikel "27" 3]
def Regelingsbesluit.instemmingNodig (b : Regelingsbesluit) : Bool :=
  b.allenOfGroep && !b.inhoudelijkInCao && !(b.verplichtBedrijfstakpensioenfonds && b.onderwerp == .pensioenWinstOfSpaar true)

/-- **Eén werknemer een ander rooster geven vraagt geen instemming**, een heel team wel. -/
theorem instemming_groep (o : Instemmingsonderwerp) : (Regelingsbesluit.mk o false false false).instemmingNodig = false ∧
    (Regelingsbesluit.mk o true false false).instemmingNodig = true := by simp [Regelingsbesluit.instemmingNodig]

/-- **De cao gaat voor de raad.** Wat vakbonden en werkgever al inhoudelijk regelden, hoeft niet nog eens langs de ondernemingsraad. -/
theorem instemming_cao (b : Regelingsbesluit) (h : b.inhoudelijkInCao = true) : b.instemmingNodig = false := by simp [Regelingsbesluit.instemmingNodig, h]

/-- Een bedrijfstakpensioenfonds neemt alleen de pensioenregeling weg uit het instemmingsrecht, geen enkel ander onderwerp. -/
theorem instemming_pensioenfonds (o : Instemmingsonderwerp) : (Regelingsbesluit.mk o true false true).instemmingNodig = false ↔ o = .pensioenWinstOfSpaar true := by
  cases o with
  | pensioenWinstOfSpaar p => cases p <;> decide
  | _ => decide

/-- Een onderdeel van een uitvoeringsovereenkomst of uitvoeringsreglement (art. 27 lid 7). -/
@[artikel "27" 7]
inductive Pensioenuitvoering where
  | premievaststelling
  /-- Maatstaven en voorwaarden voor het verhogen van pensioenen. -/
  | toeslagverlening
  | keuzeUitvoerder
  /-- Iets anders; `invloed`: het is van invloed op de pensioenovereenkomst. -/
  | overig (invloed : Bool)
  deriving DecidableEq, Repr

/-- Art. 27 lid 7: telt mee als regeling op grond van een pensioenovereenkomst. -/
@[artikel "27" 7]
def Pensioenuitvoering.alsPensioenregeling : Pensioenuitvoering → Bool
  | .overig invloed => invloed
  | _ => true

/-- Art. 27 lid 1 onder a en lid 7, en 31f: wat de raad over zo'n onderdeel te zeggen heeft: `true` instemming, `false` alleen informatie vooraf. -/
@[artikel "27" 7, artikel "31f"]
def Pensioenuitvoering.instemming (p : Pensioenuitvoering) (fonds : Bool) : Bool :=
  p.alsPensioenregeling && (Regelingsbesluit.mk (.pensioenWinstOfSpaar true) true false fonds).instemmingNodig

/-- **Een andere pensioenuitvoerder kiezen kan niet zonder de raad**, tenzij deelname aan een bedrijfstakpensioenfonds verplicht is. Dan rest de plicht om hem
te informeren (art. 31f). -/
theorem pensioenuitvoerder_kiezen (f : Bool) : Pensioenuitvoering.keuzeUitvoerder.instemming f = !f := by cases f <;> decide

/-! ## Geldigheid (art. 27 lid 2, 4 en 5) -/

/-- De weg naar het besluit (art. 27 lid 2 en 4). -/
@[artikel "27" 2, artikel "27" 4]
structure Instemmingstraject where
  /-- Lid 2: schriftelijk voorgelegd, met beweegredenen en gevolgen voor het personeel. -/
  schriftelijkToegelicht : Bool
  /-- Lid 2: hoe vaak er in een overlegvergadering over is gepraat. -/
  overlegmomenten : Nat
  /-- De raad stemde in. -/
  ingestemd : Bool
  /-- Lid 4: een verzoek om vervangende toestemming; de weigering was onredelijk, of zwaarwegende bedrijfsredenen vergen het besluit (oordeel). -/
  verzochtKantonrechter : Bool := false
  weigeringOnredelijk : Bool := false
  zwaarwegendeRedenen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 27 lid 2: de raad beslist pas na een goede toelichting en minstens één overleg. -/
@[artikel "27" 2]
def Instemmingstraject.raadKonBeslissen (t : Instemmingstraject) : Bool := t.schriftelijkToegelicht && decide (1 ≤ t.overlegmomenten)

/-- Art. 27 lid 4: de kantonrechter geeft toestemming. -/
@[artikel "27" 4]
def Instemmingstraject.toestemmingKantonrechter (t : Instemmingstraject) : Bool :=
  t.verzochtKantonrechter && !t.ingestemd && (t.weigeringOnredelijk || t.zwaarwegendeRedenen)

/-- Art. 27 lid 1, 2 en 4: de ondernemer mag het besluit nemen. Instemmen vóór het overleg telt niet: "beslist niet dan nadat". -/
@[artikel "27" 1, artikel "27" 2, artikel "27" 4]
def Instemmingstraject.gedekt (t : Instemmingstraject) : Bool := (t.ingestemd && t.raadKonBeslissen) || t.toestemmingKantonrechter

/-- **Een redelijke weigering is niet altijd het einde.** Ook als de raad goede redenen had, kan de kantonrechter toestemming geven als het bedrijf het besluit
echt nodig heeft. -/
theorem redelijkeWeigering (n : Nat) (s : Bool) : (Instemmingstraject.mk s n false true false true).gedekt = true ∧
    (Instemmingstraject.mk s n false true false false).gedekt = false := by cases s <;> simp [Instemmingstraject.gedekt, Instemmingstraject.toestemmingKantonrechter]

/-- Het beroep op nietigheid (art. 27 lid 5). -/
@[artikel "27" 5]
structure Nietigheidsberoep where
  op : Dag
  schriftelijk : Bool
  /-- De dag waarop de ondernemer zijn besluit volgens lid 2 schriftelijk meedeelde. -/
  besluitMeegedeeld : Option Dag := none
  /-- Zonder die mededeling: de dag waarop de raad van uitvoering of toepassing bleek. -/
  uitvoeringGebleken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 27 lid 5: de laatste dag voor het beroep: een maand na de mededeling, en bij gebreke daarvan na het blijken van uitvoering. `none`: de termijn loopt
niet. -/
@[artikel "27" 5]
def Nietigheidsberoep.laatsteDag (n : Nietigheidsberoep) : Option Dag :=
  (n.besluitMeegedeeld.or n.uitvoeringGebleken).bind fun d => AlgemeneTermijnenwet.einddag d (.maanden 1)

/-- Art. 27 lid 5: het beroep slaagt: schriftelijk en niet te laat. -/
@[artikel "27" 5]
def Nietigheidsberoep.tijdig (n : Nietigheidsberoep) : Bool := n.schriftelijk && n.laatsteDag.all (decide <| n.op ≤ ·)

/-- Art. 27 lid 5: wat het besluit waard is. Zonder instemming of toestemming is het nietig, maar alleen als de raad daar op tijd een beroep op doet. -/
@[artikel "27" 5]
def geldigheidBesluit (b : Regelingsbesluit) (t : Instemmingstraject) (beroep : Option Nietigheidsberoep) : Geldigheid :=
  if !b.instemmingNodig || t.gedekt then .geldig else if beroep.any (·.tijdig) then .nietig else .geldig

/-- **Zwijgt de raad een maand, dan geldt het besluit toch**, hoe duidelijk de instemming ook ontbrak. -/
theorem raadZwijgt (b : Regelingsbesluit) (t : Instemmingstraject) : geldigheidBesluit b t none = .geldig := by
  unfold geldigheidBesluit; split <;> rfl

/-- **Een besluit dat stiekem wordt ingevoerd, blijft aantastbaar.** Zolang de ondernemer niets meldt en de raad niets merkt, begint de termijn niet. -/
theorem stiekem_blijftAantastbaar (b : Regelingsbesluit) (t : Instemmingstraject) (hb : b.instemmingNodig = true) (ht : t.gedekt = false) (d : Dag) :
    geldigheidBesluit b t (some ⟨d, true, none, none⟩) = .nietig := by
  simp [geldigheidBesluit, hb, ht, Nietigheidsberoep.tijdig, Nietigheidsberoep.laatsteDag]

/-- **Melden is dus in het belang van de ondernemer zelf**: na de mededeling telt niet meer wanneer de raad iets van de uitvoering merkte. -/
theorem mededeling_beslist (d m u : Dag) (s : Bool) : (Nietigheidsberoep.mk d s (some m) (some u)).tijdig = (Nietigheidsberoep.mk d s (some m) none).tijdig := rfl

/-- Een besluit van 2 maart 2026: de raad is tot en met 2 april op tijd. -/
theorem nietigheid_maand :
    (Nietigheidsberoep.mk (Datum.nr ⟨2026, 4, 2⟩) true (some (Datum.nr ⟨2026, 3, 2⟩)) none).tijdig = true ∧
    (Nietigheidsberoep.mk (Datum.nr ⟨2026, 4, 3⟩) true (some (Datum.nr ⟨2026, 3, 2⟩)) none).tijdig = false := by decide +kernel

/-- Wat de kantonrechter na een beroep op nietigheid kan doen (art. 27 lid 6). -/
@[artikel "27" 6]
inductive Nietigheidsverzoek where
  /-- Van de raad: verbied uitvoering of toepassing. -/
  | verbodUitvoering
  /-- Van de ondernemer: verklaar dat het beroep ten onrechte is gedaan. -/
  | beroepTenOnrechte
  deriving DecidableEq, Repr

/-- Art. 27 lid 6: wie het verzoek kan doen, en wanneer het slaagt. -/
@[artikel "27" 6]
def Nietigheidsverzoek.toewijsbaar (g : Geldigheid) (door : Overlegpartij) : Nietigheidsverzoek → Bool
  | .verbodUitvoering => door == .ondernemingsraad && g == .nietig
  | .beroepTenOnrechte => door == .ondernemer && g != .nietig

/-- **Er is altijd precies één winnaar**: ofwel de raad krijgt zijn verbod, ofwel de ondernemer zijn verklaring. -/
theorem nietigheidsverzoek_eenWinnaar (b : Regelingsbesluit) (t : Instemmingstraject) (n : Option Nietigheidsberoep) :
    Nietigheidsverzoek.verbodUitvoering.toewijsbaar (geldigheidBesluit b t n) .ondernemingsraad =
      !Nietigheidsverzoek.beroepTenOnrechte.toewijsbaar (geldigheidBesluit b t n) .ondernemer := by
  cases geldigheidBesluit b t n <;> rfl

/-! ## Taken uit art. 28 -/

/-- Wat de raad bevordert of bewaakt (art. 28). -/
@[artikel "28" 1, artikel "28" 2, artikel "28" 3, artikel "28" 4]
inductive Raadstaak where
  /-- Lid 1: naleving van voorschriften over arbeidsvoorwaarden. -/
  | nalevingArbeidsvoorwaarden
  /-- Lid 1: naleving van voorschriften over arbeidsomstandigheden. -/
  | nalevingArbeidsomstandigheden
  /-- Lid 1: naleving van voorschriften over arbeids- en rusttijden. -/
  | nalevingArbeidstijden
  /-- Lid 2. -/
  | werkoverleg
  /-- Lid 2: bevoegdheden lager in de onderneming leggen. -/
  | overdragenBevoegdheden
  /-- Lid 3: tegen discriminatie, voor gelijke behandeling en de inschakeling van gehandicapten en minderheden. -/
  | gelijkeBehandeling
  /-- Lid 4. -/
  | milieuzorg
  deriving DecidableEq, Repr

/-- Of er bij de taak ook een bevoegdheid hoort waarmee de raad iets kan tegenhouden: instemming (art. 27) of advies (art. 25). Een ordening van dit project;
de wet legt het verband zelf niet. -/
@[artikel "28" 1, artikel "28" 2, artikel "28" 3, artikel "28" 4]
def Raadstaak.middel : Raadstaak → Option Instemmingsonderwerp
  | .nalevingArbeidsvoorwaarden => some .beloningOfFunctiewaardering
  | .nalevingArbeidsomstandigheden => some .arbeidsomstandigheden
  | .nalevingArbeidstijden => some .arbeidsEnRusttijden
  | .werkoverleg => some .werkoverleg
  | .overdragenBevoegdheden | .gelijkeBehandeling | .milieuzorg => none

/-- **Voor gelijke behandeling heeft de raad een taak, maar geen eigen instemmingsrecht.** Bij milieu en bevoegdheden kan hij nog adviseren (art. 25 lid 1 onder
e en l); waar wel een instemmingsrecht bij de taak hoort, is er altijd instemming nodig zolang de cao niets regelt. -/
theorem raadstaak_middel (t : Raadstaak) :
    (t.middel = none ↔ t = .gelijkeBehandeling ∨ t = .milieuzorg ∨ t = .overdragenBevoegdheden) ∧
    ∀ o, t.middel = some o → (Regelingsbesluit.mk o true false true).instemmingNodig = true := by
  cases t <;> refine ⟨by decide, ?_⟩ <;> intro o h <;> cases h <;> rfl

/-! ## Besturen van personeelsinstellingen (art. 29) -/

/-- Art. 29: het aantal bestuursleden dat de raad benoemt van een instelling voor het personeel met `n` bestuursleden: wat de ondernemer bepaalt, maar minstens
de helft. `andersBijWet`: de wet regelt het bestuur anders. -/
@[artikel "29"]
def art29_doorRaad (n bepaald : Nat) (andersBijWet : Bool) : Nat := if andersBijWet then 0 else min n (max bepaald ((n + 1) / 2))

/-- **De ondernemer kan de raad nooit in de minderheid zetten**, ook niet bij een oneven aantal bestuursleden. -/
theorem art29_helft (n b : Nat) : n ≤ 2 * art29_doorRaad n b false ∧ art29_doorRaad n b false ≤ n := by
  simp only [art29_doorRaad]; constructor <;> simp <;> omega

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Instemmen telt alleen na een schriftelijke toelichting en minstens één overleg. -/
theorem instemming_elkeEis (s : Bool) (n : Nat) : (Instemmingstraject.mk s n true false false false).gedekt = true ↔ s = true ∧ 1 ≤ n := by
  simp [Instemmingstraject.gedekt, Instemmingstraject.raadKonBeslissen, Instemmingstraject.toestemmingKantonrechter]

/-- De kantonrechter geeft alleen toestemming op verzoek, en op een van twee gronden. -/
theorem kantonrechter_elkeEis (s v o z : Bool) (n : Nat) : (Instemmingstraject.mk s n false v o z).gedekt = true ↔ v = true ∧ (o = true ∨ z = true) := by
  cases s <;> cases v <;> cases o <;> cases z <;> simp [Instemmingstraject.gedekt, Instemmingstraject.toestemmingKantonrechter]

/-- Weet de raad alleen van de uitvoering, dan loopt de maand vanaf die dag. -/
theorem nietigheid_naUitvoering : (Nietigheidsberoep.mk (Datum.nr ⟨2026, 4, 2⟩) true none (some (Datum.nr ⟨2026, 3, 2⟩))).tijdig = true ∧
    (Nietigheidsberoep.mk (Datum.nr ⟨2026, 4, 3⟩) true none (some (Datum.nr ⟨2026, 3, 2⟩))).tijdig = false := by decide +kernel

/-- De raad vraagt een verbod, de ondernemer een verklaring; andersom kan niet. -/
theorem nietigheidsverzoek_eigenPartij (g : Geldigheid) : Nietigheidsverzoek.verbodUitvoering.toewijsbaar g .ondernemer = false ∧ Nietigheidsverzoek.beroepTenOnrechte.toewijsbaar g .ondernemingsraad = false := ⟨rfl, rfl⟩

/-- Bepaalt de ondernemer dat de raad er meer dan de helft benoemt, dan geldt dat; regelt de wet het bestuur, dan benoemt de raad niemand. -/
theorem art29_voorbeelden : art29_doorRaad 5 4 false = 4 ∧ art29_doorRaad 5 1 false = 3 ∧ art29_doorRaad 5 9 false = 5 ∧ art29_doorRaad 5 4 true = 0 := by decide

end Wetgeving.WetOpDeOndernemingsraden
