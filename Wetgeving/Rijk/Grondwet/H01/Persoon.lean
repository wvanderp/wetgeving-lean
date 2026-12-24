import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Basis.Tijd
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Beslag
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.BijzondereOpsporing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding

/-!
# Grondwet, art. 10 en 13–15: privacy, communicatiegeheim, eigendom en vrijheid

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

Lichaam (art. 11) en woning (art. 12) staan in `Grondrechten.lean`.
-/

namespace Wetgeving.Grondwet

/-! ## Art. 10: persoonlijke levenssfeer -/

/-- Art. 10 lid 1: "Ieder heeft, behoudens bij of krachtens de wet te stellen beperkingen, recht op eerbiediging van zijn
persoonlijke levenssfeer." -/
@[artikel "10" 1]
def art10_lid1_beperkingToegestaan (g : Grondslag) : Bool := bijOfKrachtensDeWet g

/-- Art. 10 lid 2: regels bij het vastleggen en verstrekken van persoonsgegevens. -/
@[artikel "10" 2]
def art10_lid2_persoonsgegevens : Opdracht := ⟨.regelen, true⟩

vereist AVG voor art10_lid2_persoonsgegevens omdat "bescherming bij het verwerken van persoonsgegevens"
vereist UitvoeringswetAVG voor art10_lid2_persoonsgegevens omdat "bescherming bij het verwerken van persoonsgegevens"

/-- Art. 10 lid 3: de drie aanspraken waarover de wet regels stelt. -/
@[artikel "10" 3]
inductive Gegevensaanspraak where
  /-- Kennisneming van over hen vastgelegde gegevens. -/
  | kennisnemingGegevens
  /-- Kennisneming van het gebruik dat daarvan wordt gemaakt. -/
  | kennisnemingGebruik
  | verbetering
  deriving DecidableEq, Repr

/-- Art. 10 lid 3: de regeling is volledig als zij alle drie de aanspraken bevat, op een grondslag die mag. -/
@[artikel "10" 3]
def art10_lid3_volledig (g : Grondslag) (geregeld : List Gegevensaanspraak) : Bool :=
  Wetsterm.regelen.toegestaan g &&
    [.kennisnemingGegevens, .kennisnemingGebruik, .verbetering].all (geregeld.contains ·)

vereist AVG art "15" voor art10_lid3_volledig omdat "recht op inzage, ook in de doeleinden en ontvangers"
vereist AVG art "16" voor art10_lid3_volledig omdat "recht op rectificatie"

/-! ## Art. 13: brief- en telecommunicatiegeheim -/

/-- Een inbreuk op het brief- of telecommunicatiegeheim. -/
@[artikel "13"]
structure Communicatie_Inbreuk where
  /-- Wie het geval heeft bepaald waarin de inbreuk mag. -/
  gevalBepaaldBij : Grondslag
  machtigingRechter : Bool
  inBelangNationaleVeiligheid : Bool := false
  /-- Door of met machtiging van een aangewezen functionaris; de waarde zegt waarop die aanwijzing berust. -/
  aangewezene : Grondslag := .geen
  deriving DecidableEq, Repr

/-- Art. 13 lid 2: "Beperking van dit recht is mogelijk in de gevallen bij de wet bepaald met machtiging van de rechter
of, in het belang van de nationale veiligheid, door of met machtiging van hen die daartoe bij de wet zijn aangewezen." -/
@[artikel "13" 2]
def art13_lid2_toegestaan (b : Communicatie_Inbreuk) : Bool :=
  bijDeWet b.gevalBepaaldBij &&
    (b.machtigingRechter || (b.inBelangNationaleVeiligheid && bijDeWet b.aangewezene))

/-- Een gesloten brief openen in een strafzaak (art. 101 Wetboek van Strafvordering), gezien als inbreuk op het briefgeheim. -/
@[artikel "13" 2]
def briefOpenen (p : WetboekVanStrafvordering.Poststuk) (machtigingRC : Bool) : Communicatie_Inbreuk :=
  { gevalBepaaldBij := if p.magOpenen machtigingRC then .wet else .geen, machtigingRechter := machtigingRC }

/-- **Het Wetboek van Strafvordering voldoet aan het briefgeheim.** Mag een gesloten brief volgens art. 101 worden geopend, dan mag dat ook van de
Grondwet. -/
theorem art13_strafvordering (p : WetboekVanStrafvordering.Poststuk) (m : Bool) (hg : p.gesloten = true) (h : p.magOpenen m = true) :
    art13_lid2_toegestaan (briefOpenen p m) = true := by
  have hm : m = true := by
    cases m
    · simp [WetboekVanStrafvordering.Poststuk.magOpenen, hg] at h
    · rfl
  subst hm
  simp [art13_lid2_toegestaan, briefOpenen, h, bijDeWet]

/-- Telecommunicatie opnemen (art. 126m Wetboek van Strafvordering), gezien als inbreuk. De wet bepaalt het geval; de rechter-commissaris machtigt als
dat artikel het eist. -/
@[artikel "13" 2]
def tappen : Communicatie_Inbreuk :=
  { gevalBepaaldBij := .wet,
    machtigingRechter := (WetboekVanStrafvordering.Opsporingsbevoegdheid.eisen .tap .verdenking).machtigingRC }

/-- De tap voldoet aan art. 13, juist omdat art. 126m de machtiging eist. -/
theorem art13_tap : art13_lid2_toegestaan tappen = true := by decide

vereist WetInlichtingenEnVeiligheidsdiensten2017 art "44" voor art13_lid2_toegestaan omdat "openen van brieven door de diensten"

/-- Buiten de nationale veiligheid kan alleen de rechter toestemming geven. -/
theorem art13_rechterVereist (b : Communicatie_Inbreuk) (hr : b.machtigingRechter = false)
    (hn : b.inBelangNationaleVeiligheid = false) : art13_lid2_toegestaan b = false := by
  simp [art13_lid2_toegestaan, hr, hn]

/-- Art. 13 is strenger dan art. 10: wat art. 13 toelaat, heeft altijd een grondslag die ook voor art. 10 volstaat. -/
theorem art13_strengerDanArt10 (b : Communicatie_Inbreuk) (h : art13_lid2_toegestaan b = true) :
    art10_lid1_beperkingToegestaan b.gevalBepaaldBij = true := by
  simp only [art13_lid2_toegestaan, Bool.and_eq_true] at h
  exact bijDeWet_bijOfKrachtens _ h.1

/-- Omgekeerd niet: een lagere regeling mag de levenssfeer beperken, maar het communicatiegeheim niet, ook niet als de
rechter een machtiging geeft. -/
theorem art13_nietKrachtensWet (b : Communicatie_Inbreuk) (h : b.gevalBepaaldBij = .krachtensWet) :
    art10_lid1_beperkingToegestaan b.gevalBepaaldBij = true ∧ art13_lid2_toegestaan b = false := by
  simp [art10_lid1_beperkingToegestaan, art13_lid2_toegestaan, h, bijDeWet, bijOfKrachtensDeWet]

/-! ## Art. 14: onteigening en eigendomsbeperking -/

/-- Hoe het staat met de schadeloosstelling op het moment van onteigening. -/
@[artikel "14"]
inductive Schadeloosstelling where
  | voorafVerzekerd
  /-- Er komt een schadeloosstelling, maar zij is niet vooraf verzekerd. -/
  | achteraf
  | geen
  deriving DecidableEq, Repr

/-- Een onteigening. Algemeen belang en nood zijn open normen. -/
@[artikel "14"]
structure Onteigening where
  algemeenBelang : Bool
  schadeloosstelling : Schadeloosstelling
  /-- Naar bij of krachtens de wet te stellen voorschriften. -/
  volgensVoorschriften : Bool
  /-- Lid 2: in geval van nood is onverwijld onteigening geboden. -/
  noodOnverwijld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 14 lid 1 en 2. De nood van lid 2 schrapt alleen het woord "vooraf", niet de schadeloosstelling zelf. -/
@[artikel "14" 1, artikel "14" 2]
def art14_onteigeningToegestaan (o : Onteigening) : Bool :=
  o.algemeenBelang && o.volgensVoorschriften &&
    match o.schadeloosstelling with
    | .voorafVerzekerd => true
    | .achteraf => o.noodOnverwijld
    | .geen => false

vereist Omgevingswet art "11.1" voor art14_onteigeningToegestaan omdat "onteigening in het algemeen belang"
vereist Omgevingswet art "15.17" voor art14_onteigeningToegestaan omdat "recht op schadeloosstelling"

/-- Onteigenen zonder schadeloosstelling mag nooit, ook niet in nood. -/
theorem art14_nooitZonder (o : Onteigening) (h : o.schadeloosstelling = .geen) :
    art14_onteigeningToegestaan o = false := by
  simp [art14_onteigeningToegestaan, h]

/-- Art. 14 lid 3: wat het bevoegd gezag met eigendom doet zonder te onteigenen. -/
@[artikel "14" 3]
inductive Eigendomsingreep where
  | vernietigd | onbruikbaarGemaakt | uitoefeningBeperkt
  deriving DecidableEq, Repr

/-- Art. 14 lid 3: een recht op vergoeding bestaat alleen "in de gevallen bij of krachtens de wet bepaald". `geval` geeft
per ingreep de grondslag van zo'n aanwijzing. -/
@[artikel "14" 3]
def art14_lid3_vergoeding (geval : Eigendomsingreep → Grondslag) (i : Eigendomsingreep)
    (inAlgemeenBelang doorBevoegdGezag : Bool) : Bool :=
  inAlgemeenBelang && doorBevoegdGezag && bijOfKrachtensDeWet (geval i)

vereist AlgemeneWetBestuursrecht art "4:126" voor art14_lid3_vergoeding omdat "nadeelcompensatie"

/-- Wie door onteigening alles verliest, heeft altijd recht op schadeloosstelling; wie zijn zaak vernietigd ziet, alleen
als een regeling dat bepaalt. -/
theorem art14_lid3_geenZelfstandigRecht (i : Eigendomsingreep) :
    art14_lid3_vergoeding (fun _ => .geen) i true true = false := rfl

/-! ## Art. 15: vrijheidsontneming -/

/-- Een vrijheidsontneming. De dagen zijn dagnummers. -/
@[artikel "15"]
structure Vrijheidsontneming where
  /-- Waarop het geval berust. -/
  grondslag : Grondslag
  opRechterlijkBevel : Bool
  /-- Dag waarop de betrokkene de rechter om invrijheidstelling verzoekt. -/
  verzoek : Option Dag := none
  /-- Dag waarop de rechter hem hoort. -/
  gehoord : Option Dag := none
  /-- Het oordeel van de rechter: de vrijheidsontneming is onrechtmatig. -/
  onrechtmatigGeoordeeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 15 lid 1: "Buiten de gevallen bij of krachtens de wet bepaald mag niemand zijn vrijheid worden ontnomen." -/
@[artikel "15" 1]
def art15_lid1_toegestaan (v : Vrijheidsontneming) : Bool := bijOfKrachtensDeWet v.grondslag

/-- Art. 15 lid 2, eerste zin: wie anders dan op rechterlijk bevel vastzit, kan de rechter om vrijlating verzoeken. -/
@[artikel "15" 2]
def art15_lid2_magVerzoeken (v : Vrijheidsontneming) : Bool := !v.opRechterlijkBevel

/-- Art. 15 lid 2, tweede zin: de termijn waarbinnen de rechter hoort, wordt "bij de wet" bepaald. -/
@[artikel "15" 2]
def art15_lid2_termijn : Opdracht := ⟨.wetZelf, true⟩

/-- Art. 15 lid 2, tweede zin: is de verzoeker op tijd gehoord? `termijn` is de wettelijke termijn in dagen. -/
@[artikel "15" 2]
def art15_lid2_tijdigGehoord (v : Vrijheidsontneming) (termijn : Nat) : Bool :=
  match v.verzoek, v.gehoord with
  | none, _ => true
  | some _, none => false
  | some d, some g => decide (d ≤ g) && decide (g ≤ d + termijn)

/-- Art. 15 lid 2, derde zin: de rechter "gelast de onmiddellijke invrijheidstelling, indien hij de vrijheidsontneming
onrechtmatig oordeelt". Hij heeft dan geen keuze. -/
@[artikel "15" 2]
def art15_lid2_moetVrijlaten (v : Vrijheidsontneming) : Bool :=
  art15_lid2_magVerzoeken v && v.verzoek.isSome && v.onrechtmatigGeoordeeld

vereist Vreemdelingenwet2000 art "94" voor art15_lid2_tijdigGehoord omdat "termijn waarbinnen de rechtbank de vreemdeling hoort"
/-- Art. 15 lid 2: voor een verdachte in verzekering is de termijn die van art. 59a Wetboek van Strafvordering: drie dagen en achttien uur na de
aanhouding, ook zonder verzoek. Tijden in minuten. -/
@[artikel "15" 2]
def art15_lid2_verdachteGehoord (aanhouding : Nat) (voorgeleid vrijgelaten : Option Nat) : Bool :=
  WetboekVanStrafvordering.art59a_opTijd aanhouding voorgeleid vrijgelaten

/-- Art. 15 lid 3: berechting binnen een redelijke termijn. Alleen voor hem die vastzit "met het oog daarop", dus in
voorlopige hechtenis en niet in vreemdelingenbewaring. -/
@[artikel "15" 3]
def art15_lid3_nageleefd (metOogOpBerechting binnenRedelijkeTermijn : Bool) : Bool :=
  !metOogOpBerechting || binnenRedelijkeTermijn

/-- Art. 15 lid 4: een grondrecht van een gedetineerde kan worden beperkt "voor zover [het] zich niet met de
vrijheidsontneming verdraagt", en alleen als hij rechtmatig vastzit. -/
@[artikel "15" 4]
def art15_lid4_beperkingToegestaan (rechtmatigVastgehouden verdraagtZichMetDetentie : Bool) : Bool :=
  rechtmatigVastgehouden && !verdraagtZichMetDetentie

/-- Oordeelt de rechter dat iemand onrechtmatig vastzit, dan vervalt ook de grond om zijn andere rechten te beperken. -/
theorem art15_onrechtmatig (v : Vrijheidsontneming) (verdraagt : Bool) (h : art15_lid2_moetVrijlaten v = true) :
    art15_lid4_beperkingToegestaan (!v.onrechtmatigGeoordeeld) verdraagt = false := by
  simp_all [art15_lid2_moetVrijlaten, art15_lid4_beperkingToegestaan]

end Wetgeving.Grondwet
