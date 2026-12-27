import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Verantwoording

/-!
# Comptabiliteitswet 2016, hoofdstuk 7 § 2: onderzoek, goedkeuring en bezwaar van de Rekenkamer (art. 7.14–7.23 en 7.37–7.39)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>

Aan welke normen zij toetst (art. 7.12 en 7.13), staat in `H03/Normen.lean`.
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Bezwaar en indemniteit (art. 7.21, 7.22 en 2.37 lid 3) -/

/-- Een bezwaar van de Rekenkamer tegen een minister (art. 7.21 en 7.22). -/
@[artikel "7.21" 1, artikel "7.21" 2, artikel "7.21" 3, artikel "7.21" 4, artikel "7.22" 1, artikel "7.22" 2, artikel "7.22" 3]
structure Bezwaar where
  /-- Art. 7.21 lid 2: de minister ontving de mededeling. -/
  ontvangen : Dag
  /-- Art. 7.22 lid 1 en 2: het bezwaar is gehandhaafd en op deze dag meegedeeld aan de minister en aan Financiën. -/
  gehandhaafd : Option Dag
  /-- Art. 7.22 lid 3: het gaat over de rechtmatigheid. -/
  rechtmatigheid : Bool
  deriving DecidableEq, Repr

/-- Art. 7.21 lid 3: de laatste dag waarop de minister kan melden wat hij eraan doet. -/
@[artikel "7.21" 3]
def Bezwaar.antwoordUiterlijk (b : Bezwaar) : Dag := Kalender.maandenLater b.ontvangen 1

/-- Art. 7.21 lid 4: mag de Rekenkamer op deze dag haar eindbeslissing nemen? "Na afloop van deze termijn", dus ook als de minister eerder antwoordt. -/
@[artikel "7.21" 4]
def Bezwaar.magBeslissen (b : Bezwaar) (dag : Dag) : Bool := decide (b.antwoordUiterlijk < dag)

/-- Art. 7.22 lid 3: is een indemniteitswet nodig? -/
@[artikel "7.22" 1, artikel "7.22" 3]
def Bezwaar.indemniteitNodig (b : Bezwaar) : Bool := b.gehandhaafd.isSome && b.rechtmatigheid

/-- Art. 7.22 lid 3: uiterste dag voor het voorstel van een indemniteitswet: twee maanden na de mededeling. -/
@[artikel "7.22" 3]
def Bezwaar.indemniteitUiterlijk (b : Bezwaar) : Option Dag := if b.rechtmatigheid then b.gehandhaafd.map (Kalender.maandenLater · 2) else none

/-- Art. 7.22 lid 4: moet de Rekenkamer de Tweede Kamer waarschuwen dat het voorstel er niet is? -/
@[artikel "7.22" 4]
def Bezwaar.moetKamerWaarschuwen (b : Bezwaar) (ingediend : Option Dag) (dag : Dag) : Bool := b.indemniteitUiterlijk.any fun u => decide (u < dag) && !ingediend.any (fun i => decide (i ≤ dag))

/-- Art. 7.22 lid 5: een gehandhaafd bezwaar over iets anders dan rechtmatigheid komt in het rapport (lid 6: het kan ook bij het Financieel jaarverslag). -/
@[artikel "7.22" 5, artikel "7.22" 6]
def Bezwaar.inRapport (b : Bezwaar) : Bool := b.gehandhaafd.isSome && !b.rechtmatigheid

/-- Art. 2.37 lid 3: stuurde de minister zijn standpunt op tijd: vóór de Tweede Kamer het jaarverslag behandelt? -/
@[artikel "2.37" 3]
def standpuntTijdig (b : Bezwaar) (standpunt : Option Dag) (behandeling : Dag) : Bool := b.gehandhaafd.isNone || standpunt.any fun s => decide (s < behandeling)

/-- De decharge bij dit bezwaar: een indemniteitswet telt alleen mee als zij nodig is. -/
@[artikel "2.40" 2, artikel "7.14" 3, artikel "7.22" 3]
def Bezwaar.decharge (b : Bezwaar) (verklaring slotwet indemniteitswetAangenomen tweede eerste : Bool) : Decharge :=
  ⟨verklaring, slotwet, if b.indemniteitNodig then some indemniteitswetAangenomen else none, tweede, eerste⟩

/-- **Onrechtmatig uitgegeven geld blokkeert de decharge tot er een indemniteitswet is; verspild geld niet.** Een bezwaar over slordig of ondoelmatig beheer staat alleen in het rapport. -/
theorem bezwaar_blokkeertDecharge (o d : Dag) : ((Bezwaar.mk o (some d) true).decharge true true false true true).verleend = false ∧ ((Bezwaar.mk o (some d) true).decharge true true true true true).verleend = true ∧ ((Bezwaar.mk o (some d) false).decharge true true false true true).verleend = true ∧
    ((Bezwaar.mk o none true).decharge true true false true true).verleend = true ∧ (Bezwaar.mk o (some d) false).inRapport = true ∧ (Bezwaar.mk o (some d) true).inRapport = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- De termijnen op de kalender: bezwaar ontvangen op 31 januari 2028. De minister antwoordt uiterlijk 29 februari, de Rekenkamer beslist vanaf 1 maart; het wetsvoorstel volgt binnen twee maanden. Een voorstel dat op tijd komt, voorkomt de waarschuwing aan de Kamer. -/
theorem bezwaar_termijnen : let d (m g : Nat) := Datum.nr ⟨2028, m, g⟩; let b : Bezwaar := ⟨d 1 31, some (d 3 1), true⟩
    b.antwoordUiterlijk = d 2 29 ∧ b.magBeslissen (d 2 29) = false ∧ b.magBeslissen (d 3 1) = true ∧ b.indemniteitUiterlijk = some (d 5 1) ∧ b.moetKamerWaarschuwen none (d 5 1) = false ∧ b.moetKamerWaarschuwen none (d 5 2) = true ∧ b.moetKamerWaarschuwen (some (d 4 30)) (d 5 2) = false ∧
    standpuntTijdig b (some (d 5 20)) (d 6 1) = true ∧ standpuntTijdig b (some (d 6 1)) (d 6 1) = false ∧ standpuntTijdig b none (d 6 1) = false ∧ standpuntTijdig { b with gehandhaafd := none } none (d 6 1) = true := by decide +kernel

/-! ## Rapporten (art. 7.14, 7.15, 7.17, 7.23, 7.30 en 7.32) -/

/-- Waarop een rapport van de Rekenkamer berust. -/
@[artikel "7.14" 1, artikel "7.17" 1, artikel "7.23", artikel "7.30" 1, artikel "7.32" 1]
inductive Onderzoekssoort where
  /-- Art. 7.12: bij het jaarverslag. -/
  | verantwoording
  /-- Art. 7.16: werkt het beleid, en tegen welke kosten? -/
  | doelmatigheid
  /-- Art. 7.23, 7.24 en 7.28: op verzoek, of naar geld buiten het Rijk. -/
  | overig
  /-- Art. 7.31: de verklaring over EU-geld. -/
  | euVerklaring
  deriving DecidableEq, Repr

/-- Art. 7.15 lid 1, 7.17 lid 1, 7.30 lid 1 en 7.32 lid 1: wie het rapport krijgt. -/
@[artikel "7.15" 1, artikel "7.17" 1, artikel "7.30" 1, artikel "7.32" 1]
def Onderzoekssoort.ontvangers : Onderzoekssoort → List Partij
  | .euVerklaring => [.tweedeKamer, .eersteKamer, .ministerVanFinancien]
  | _ => [.tweedeKamer, .eersteKamer, .koning]

/-- Art. 7.12, 7.16, 7.23, 7.24, 7.28 en 7.31: moet de Rekenkamer het onderzoek doen ("onderzoekt") of mag zij kiezen ("kan")? -/
@[artikel "7.16", artikel "7.23", artikel "7.24", artikel "7.28", artikel "7.31"]
def Onderzoekssoort.plicht : Onderzoekssoort → Bool
  | .overig => false
  | _ => true

/-- Een rapport vóór vaststelling (art. 7.14 lid 4 en 5, 7.17 lid 3 en 4 en 7.30 lid 4 en 5). -/
@[artikel "7.14" 4, artikel "7.14" 5, artikel "7.17" 3, artikel "7.17" 4, artikel "7.30" 4, artikel "7.30" 5, artikel "7.32" 2]
structure Conceptrapport where
  /-- De minister kon binnen een redelijke termijn reageren. Dat hij het deed, hoeft niet. -/
  gelegenheidTotReactie : Bool
  /-- Er staan gegevens in die naar hun aard vertrouwelijk zijn. -/
  vertrouwelijkeGegevens : Bool
  deriving DecidableEq, Repr

/-- Mag het rapport zo worden vastgesteld? Voor alle vier de soorten gelden dezelfde regels (art. 7.32 lid 2 past die van art. 7.30 toe). -/
@[artikel "7.14" 4, artikel "7.14" 5, artikel "7.17" 3, artikel "7.17" 4, artikel "7.30" 4, artikel "7.30" 5, artikel "7.32" 2]
def Conceptrapport.vaststelbaar (r : Conceptrapport) : Bool := r.gelegenheidTotReactie && !r.vertrouwelijkeGegevens

/-- Aan wie vertrouwelijke gegevens uit een onderzoek mogen (art. 7.14 lid 5, 7.17 lid 4, 7.30 lid 5, 7.37 lid 2 en 7.38 lid 3). -/
@[artikel "7.14" 5, artikel "7.17" 4, artikel "7.30" 5, artikel "7.37" 1, artikel "7.37" 2, artikel "7.38" 1, artikel "7.38" 2, artikel "7.38" 3]
inductive Vertrouwensontvanger where
  /-- Vertrouwelijk ter kennisneming; de Rekenkamer kan het doen, zij hoeft niet. -/
  | statenGeneraal
  /-- Art. 7.37: van Aruba, Curaçao, Sint Maarten of Caribisch Nederland. -/
  | rekenkamerKoninkrijk
  /-- Art. 7.38. -/
  | buitenlandseRekenkamer
  | publiek
  deriving DecidableEq, Repr

@[inherit_doc Vertrouwensontvanger, artikel "7.14" 5, artikel "7.17" 4, artikel "7.30" 5, artikel "7.37" 2, artikel "7.38" 3]
def Vertrouwensontvanger.magVertrouwelijk (v : Vertrouwensontvanger) : Bool := v == .statenGeneraal

/-- **De minister mag reageren, maar het rapport niet tegenhouden.** Geheimen staan er niet in; alleen het parlement kan ze horen, een zusterrekenkamer niet. Zelf kiezen kan de Rekenkamer bij onderzoek op verzoek: ook de Tweede Kamer kan haar niet dwingen. -/
theorem rapport_regels (g v : Bool) (o : Vertrouwensontvanger) (s : Onderzoekssoort) : ((Conceptrapport.mk g v).vaststelbaar = true ↔ g = true ∧ v = false) ∧ (o.magVertrouwelijk = true ↔ o = .statenGeneraal) ∧ (s.plicht = false ↔ s = .overig) ∧ (s.ontvangers.contains .koning = false ↔ s = .euVerklaring) ∧ s.ontvangers.contains .tweedeKamer = true ∧
    s.ontvangers.contains .eersteKamer = true ∧ Onderzoekssoort.verantwoording.ontvangers = Cyclusstuk.rapportRekenkamer.naar := by
  cases g <;> cases v <;> cases o <;> cases s <;> decide

/-- Art. 7.17 lid 2, 7.30 lid 2 en 3 en 7.32 lid 2: krijgt ook een ander het rapport? -/
@[artikel "7.17" 2, artikel "7.30" 2, artikel "7.30" 3, artikel "7.32" 2]
inductive Meelezer where
  /-- De instelling die op een rechtspersoon met een wettelijke taak toeziet (art. 7.34 lid 8). -/
  | toezichthouder
  /-- Het bestuur van een gemeente, provincie of waterschap die samen met de Staat aandelen houdt (art. 7.24 onder f). -/
  | medeaandeelhouder
  deriving DecidableEq, Repr

@[inherit_doc Meelezer, artikel "7.17" 2, artikel "7.30" 2, artikel "7.30" 3, artikel "7.32" 2]
def Onderzoekssoort.krijgtAfschrift (s : Onderzoekssoort) : Meelezer → Bool
  | .toezichthouder => s != .verantwoording
  | .medeaandeelhouder => s == .overig

/-- De medeaandeelhouder leest alleen mee bij een onderzoek naar het bedrijf zelf. -/
theorem afschrift_wie (s : Onderzoekssoort) : (s.krijgtAfschrift .medeaandeelhouder = true → s.krijgtAfschrift .toezichthouder = true) ∧ (s.krijgtAfschrift .toezichthouder = false ↔ s = .verantwoording) ∧ Onderzoekssoort.doelmatigheid.krijgtAfschrift .medeaandeelhouder = false ∧ Onderzoekssoort.overig.krijgtAfschrift .medeaandeelhouder = true := by cases s <;> decide

/-- Wat de Rekenkamer op 1 juni inlevert (art. 7.15). -/
@[artikel "7.15" 1, artikel "7.15" 2]
inductive Rapportvorm where
  | definitief
  /-- Lid 2: over de stand van het onderzoek; het definitieve rapport en de verklaring volgen zo spoedig mogelijk. -/
  | voorlopig
  deriving DecidableEq, Repr

@[inherit_doc Rapportvorm, artikel "7.15" 1, artikel "7.15" 2]
def rapportOp1Juni (onderzoekAf : Bool) : Rapportvorm := if onderzoekAf then .definitief else .voorlopig

/-- Art. 7.14 lid 2 en 7.15: is de verklaring van goedkeuring er al? -/
@[artikel "7.14" 2, artikel "7.15" 1, artikel "7.15" 2]
def verklaringAfgegeven (vorm : Rapportvorm) : Bool := vorm == .definitief

/-- **Een voorlopig rapport houdt de decharge op**, ook als de Kamers verder klaar zijn. -/
theorem voorlopigRapport_geenDecharge (b : Bezwaar) (s i t e : Bool) : (b.decharge (verklaringAfgegeven (rapportOp1Juni false)) s i t e).verleend = false ∧ verklaringAfgegeven (rapportOp1Juni true) = true := by
  simp [Bezwaar.decharge, Decharge.verleend, Decharge.mogelijk, verklaringAfgegeven, rapportOp1Juni]

/-- Art. 7.14 lid 3: onder welk voorbehoud de verklaring wordt gegeven. -/
@[artikel "7.14" 3]
def voorbehouden (slotverschillen : Bool) (b : Option Bezwaar) : List String :=
  (if slotverschillen then ["vaststelling van de slotverschillen"] else []) ++ (if b.any (·.indemniteitNodig) then ["indemniteitswet"] else [])

/-- Het voorbehoud loopt gelijk met wat art. 2.40 lid 2 voor de decharge vraagt: staat de indemniteitswet erin, dan is zij ook daar nodig. -/
theorem voorbehoud_alsDecharge (b : Bezwaar) (s i : Bool) : (voorbehouden s (some b)).contains "indemniteitswet" = (b.decharge true true i true true).indemniteitswet.isSome := by
  cases h : b.indemniteitNodig <;> cases s <;> simp [voorbehouden, Bezwaar.decharge, h]

/-! ## Bevoegdheden binnen het Rijk (art. 7.18–7.20 en 7.39) -/

/-- Iets wat de Rekenkamer voor haar onderzoek wil zien. -/
@[artikel "7.18" 1, artikel "7.18" 2, artikel "7.18" 5, artikel "7.18" 6, artikel "7.19", artikel "7.20" 1]
inductive Onderzoeksbron where
  /-- Art. 7.18 lid 1: goederen, administraties en documenten bij het Rijk. -/
  | rijk
  /-- Art. 7.18 lid 2 en 6: dossiers van de accountant van een minister of college. -/
  | accountant
  /-- Art. 7.18 lid 5: inlichtingen van ministers en colleges. -/
  | inlichtingen
  /-- Art. 7.19: een derde die de administratie doet. -/
  | uitbesteed
  /-- Art. 7.20: geheime uitgaven; alleen het college zelf, eventueel met medewerkers. -/
  | geheim (doorCollege : Bool)
  deriving DecidableEq, Repr

/-- Art. 7.18 lid 1–6, 7.19 en 7.20: mag de Rekenkamer erbij? Zij beoordeelt zelf wat nodig is, en controles van anderen beperken haar niet (lid 3). -/
@[artikel "7.18" 1, artikel "7.18" 2, artikel "7.18" 3, artikel "7.18" 4, artikel "7.18" 5, artikel "7.18" 6, artikel "7.19", artikel "7.20" 1, artikel "7.20" 2]
def Onderzoeksbron.toegang (nodigVolgensRekenkamer belangRijk _alDoorAnderenGecontroleerd : Bool) : Onderzoeksbron → Bool
  | .geheim doorCollege => nodigVolgensRekenkamer && belangRijk && doorCollege
  | _ => nodigVolgensRekenkamer && belangRijk

/-- **Voor de Rekenkamer heeft het Rijk geen geheimen**, maar de geheime uitgaven bekijkt het college zelf. Dat een ander al controleerde, is geen reden om haar te weigeren. -/
theorem rekenkamer_toegang (b : Onderzoeksbron) (a : Bool) : b.toegang true true a = b.toegang true true (!a) ∧ (b.toegang true true a = false ↔ b = .geheim false) ∧ b.toegang false true a = false ∧ b.toegang true false a = false ∧ (Begrotingsartikel.mk 1 "Geheim" 5 5 0 .geheim).magUitgeven 5 = true := by
  rcases b with _ | _ | _ | _ | c <;> cases a <;> first | decide | (cases c <;> decide)

/-- Art. 7.39: mededelingen die de Rekenkamer in het algemeen belang nodig vindt, en aan wie. -/
@[artikel "7.39"]
def mededelingAan (nodigVolgensRekenkamer : Bool) : List Partij := if nodigVolgensRekenkamer then [.ministerVanFinancien, .elkeMinister, .tweedeKamer, .eersteKamer] else []

/-- Zij kan dus ook buiten een rapport om naar de Kamers stappen; de Koning staat er niet bij. -/
theorem mededeling_kamers : (mededelingAan true).contains .tweedeKamer = true ∧ (mededelingAan true).contains .eersteKamer = true ∧ (mededelingAan true).contains .koning = false ∧ mededelingAan false = [] := by decide

end Wetgeving.Comptabiliteitswet2016
