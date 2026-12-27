import Wetgeving.Rijk.Comptabiliteitswet2016.H06.Toezicht

/-!
# Comptabiliteitswet 2016, hoofdstuk 7 § 3: de Rekenkamer buiten het Rijk (art. 7.24–7.29 en 7.34–7.36)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Wie zij kan onderzoeken (art. 7.24 en 7.28) -/

/-- Het aandelenbezit in een nv of bv, in aandelen (art. 7.24 onder e en f). -/
@[artikel "7.24"]
structure Staatsaandelen where
  geplaatst : Nat
  staat : Nat
  /-- Van gemeenten, provincies en waterschappen samen. -/
  decentraal : Nat
  deriving DecidableEq, Repr

/-- Art. 7.24 onder e: "5% of meer". -/
@[artikel "7.24"]
def Staatsaandelen.onderE (a : Staatsaandelen) : Bool := decide (0 < a.staat) && decide (5 * a.geplaatst ≤ 100 * a.staat)

/-- Art. 7.24 onder f: samen met decentrale overheden "meer dan 50%", hoe klein het deel van de Staat ook is. -/
@[artikel "7.24"]
def Staatsaandelen.onderF (a : Staatsaandelen) : Bool := decide (0 < a.staat) && decide (0 < a.decentraal) && decide (a.geplaatst < 2 * (a.staat + a.decentraal))

/-- Wie de Rekenkamer buiten het Rijk kan onderzoeken (art. 7.24 en 7.28). -/
@[artikel "7.24", artikel "7.28"]
inductive Onderzochte where
  /-- Art. 7.24 onder a en 7.28: een ontvanger van geld. -/
  | ontvanger (soort : Organisatiesoort) (vorm : Rechtsvorm) (steun : Overheidssteun)
  /-- Onder b. -/
  | wettelijkeTaak (o : Organisatie)
  /-- Onder c: een leverancier voor een publieke taak die de rijksbegroting betaalt; `controlerecht`: de Staat bedong controle. -/
  | leverancier (vorm : Rechtsvorm) (controlerecht : Bool)
  /-- Onder d. -/
  | gemeenschappelijkeRegeling (rijkNeemtDeel : Bool)
  /-- Onder e en f. -/
  | vennootschap (a : Staatsaandelen)
  deriving DecidableEq, Repr

/-- Art. 7.24 en 7.28: kan de Rekenkamer een onderzoek doen? De groep ontvangers is dezelfde als bij het toezicht van de minister (art. 6.1). -/
@[artikel "7.24", artikel "7.28"]
def Onderzochte.onderzoekbaar : Onderzochte → Bool
  | .ontvanger _ vorm steun => steun.toezicht vorm
  | .wettelijkeTaak o => o.metWettelijkeTaak
  | .leverancier vorm controlerecht => vorm.genoemd && controlerecht
  | .gemeenschappelijkeRegeling d => d
  | .vennootschap a => a.onderE || a.onderF

/-! ## Hoe ver zij kan gaan (art. 7.34–7.36) -/

/-- Hoe diep de Rekenkamer kan graven. -/
@[artikel "7.34" 3, artikel "7.34" 4, artikel "7.35" 1, artikel "7.35" 2]
inductive Reikwijdte where
  /-- Er is geen bevoegdheid bij de instelling zelf. -/
  | geen
  /-- Art. 7.35 lid 1: alleen jaarrekeningen en accountantsrapporten, via de minister. -/
  | jaarrekeningViaMinister
  /-- Art. 7.34: ook onderzoek ter plaatse in de administratie. -/
  | volledig
  deriving DecidableEq, Repr

/-- Art. 7.35: bij een vennootschap. De Staat alleen boven de helft (lid 2), of samen met decentrale overheden (lid 3): volledig. Vanaf 5%: alleen de jaarrekening (lid 1). -/
@[artikel "7.35" 1, artikel "7.35" 2, artikel "7.35" 3]
def Staatsaandelen.reikwijdte (a : Staatsaandelen) : Reikwijdte :=
  if a.geplaatst < 2 * a.staat || a.onderF then .volledig else if a.onderE then .jaarrekeningViaMinister else .geen

/-- Art. 7.34 lid 4 en 10, 7.35 en 7.36: hoe ver bij deze onderzochte? Lid 10 sluit andere overheden en financiële ondernemingen uit. Interpretatiekeuze: art. 7.36 past alleen lid 1–9 toe, dus bij EU-geld geldt lid 10 niet. -/
@[artikel "7.34" 4, artikel "7.34" 10, artikel "7.35" 1, artikel "7.35" 2, artikel "7.35" 3, artikel "7.36"]
def Onderzochte.reikwijdte (financieleOnderneming : Bool) (o : Onderzochte) : Reikwijdte :=
  if !o.onderzoekbaar then .geen else match o with
    | .vennootschap a => a.reikwijdte
    | .ontvanger _ _ (.europees _) => .volledig
    | .ontvanger soort _ _ => if soort.andereOverheid || financieleOnderneming then .geen else .volledig
    | .wettelijkeTaak _ | .leverancier _ _ | .gemeenschappelijkeRegeling _ => if financieleOnderneming then .geen else .volledig

vereist WetOpHetFinancieelToezicht art "1:1" voor Onderzochte.reikwijdte omdat "financiële ondernemingen en elektronischgeldinstellingen"

/-- **De Rekenkamer mag een gemeente met rijkssubsidie wel onderzoeken, maar heeft daar geen enkele bevoegdheid.** Art. 7.24 noemt elke rechtspersoon die subsidie krijgt; art. 7.34 lid 10 neemt voor gemeenten alle middelen weg. Voor Europees geld geldt die uitsluiting niet. -/
theorem gemeente_zonderBevoegdheid (f : Bool) : let g (s : Overheidssteun) : Onderzochte := .ontvanger .gemeente .rechtspersoon s
    (g .rijk).onderzoekbaar = true ∧ (g .rijk).reikwijdte f = .geen ∧ (g (.europees true)).reikwijdte f = .volledig ∧ (Onderzochte.ontvanger .rechtspersoon .rechtspersoon .rijk).reikwijdte false = .volledig ∧ (Onderzochte.ontvanger .rechtspersoon .rechtspersoon .rijk).reikwijdte true = .geen := by cases f <;> decide

/-- **Bij 5% van de aandelen ziet de Rekenkamer de jaarrekening, bij de helft nog steeds niet meer, en pas bij een aandeel meer alles.** Heeft de Staat één aandeel en gemeenten de rest, dan kan zij wel volledig onderzoek doen. -/
theorem vennootschap_trap : (Staatsaandelen.mk 1000 49 0).reikwijdte = .geen ∧ (Staatsaandelen.mk 1000 50 0).reikwijdte = .jaarrekeningViaMinister ∧ (Staatsaandelen.mk 1000 500 0).reikwijdte = .jaarrekeningViaMinister ∧ (Staatsaandelen.mk 1000 501 0).reikwijdte = .volledig ∧ (Staatsaandelen.mk 1000 1 500).reikwijdte = .volledig ∧
    (Staatsaandelen.mk 1000 1 499).reikwijdte = .geen ∧ (Staatsaandelen.mk 1000 0 1000).reikwijdte = .geen := by decide

/-- Wie niet te onderzoeken is, daar heeft de Rekenkamer ook niets te zoeken; en bij een vennootschap is er altijd wel iets te zien als zij haar mag onderzoeken. -/
theorem vennootschap_onderzoekbaar (a : Staatsaandelen) (f : Bool) : ((Onderzochte.vennootschap a).reikwijdte f = .geen ↔ (Onderzochte.vennootschap a).onderzoekbaar = false) := by
  have hE : (Onderzochte.vennootschap a).onderzoekbaar = (a.onderE || a.onderF) := rfl
  have hR : (Onderzochte.vennootschap a).reikwijdte f = if !(a.onderE || a.onderF) then .geen else a.reikwijdte := rfl
  rw [hE, hR]
  unfold Staatsaandelen.reikwijdte
  cases a.onderE <;> cases a.onderF <;> by_cases h : a.geplaatst < 2 * a.staat <;> simp [h]

/-- Een vennootschap waarvan zo'n vennootschap meer dan de helft heeft (art. 7.35 lid 2 en 3). -/
@[artikel "7.35" 2, artikel "7.35" 3]
def dochterReikwijdte (moeder : Staatsaandelen) (meerDanHelft : Bool) : Reikwijdte := if meerDanHelft && moeder.reikwijdte == .volledig then .volledig else .geen

/-- **Een dochter van een bedrijf waarin de Staat precies de helft heeft, valt buiten beeld.** -/
theorem dochter_vanHelft : dochterReikwijdte ⟨100, 50, 0⟩ true = .geen ∧ dochterReikwijdte ⟨100, 51, 0⟩ true = .volledig ∧ dochterReikwijdte ⟨100, 51, 0⟩ false = .geen := by decide

/-- De leverancier en de overige gevallen: controle moet zijn bedongen, en het Rijk moet meedoen. -/
theorem onderzoekbaar_rest (v : Rechtsvorm) (c : Bool) (o : Organisatie) (f : Bool) : (Onderzochte.leverancier v false).onderzoekbaar = false ∧ (Onderzochte.leverancier .rechtspersoon true).reikwijdte false = .volledig ∧ (Onderzochte.leverancier .rechtspersoon true).reikwijdte true = .geen ∧ (Onderzochte.gemeenschappelijkeRegeling c).onderzoekbaar = c ∧
    (Onderzochte.gemeenschappelijkeRegeling true).reikwijdte false = .volledig ∧ (Onderzochte.wettelijkeTaak o).onderzoekbaar = o.metWettelijkeTaak ∧ (Onderzochte.ontvanger .rechtspersoon .maatschap (.europees f)).onderzoekbaar = false := by
  refine ⟨by simp [Onderzochte.onderzoekbaar], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Stappen bij de instelling (art. 7.34 lid 1–5, 7 en 9). -/
@[artikel "7.34" 1, artikel "7.34" 2, artikel "7.34" 3, artikel "7.34" 4, artikel "7.34" 5, artikel "7.34" 7]
inductive Rekenkamerstap where
  /-- Lid 2: kijken wat de minister of de toezichthouder al heeft. -/
  | dossierBijMinister
  /-- Lid 3: doorvragen bij de instelling; `aanleiding`. -/
  | nadereInlichtingen (aanleiding : Bool)
  /-- Lid 4. -/
  | administratieonderzoek
  /-- Lid 5. -/
  | accountantsdossier
  deriving DecidableEq, Repr

/-- Art. 7.34 lid 2–5 en 7 en 7.35 lid 1: mag de stap, bij deze reikwijdte? `algemeenBelang` (lid 7) is ruimer dan het "belang van het Rijk" waar de minister aan vastzit (art. 6.3 lid 8). -/
@[artikel "7.34" 2, artikel "7.34" 3, artikel "7.34" 4, artikel "7.34" 5, artikel "7.34" 7, artikel "7.35" 1]
def Rekenkamerstap.mag (r : Reikwijdte) (algemeenBelang : Bool) : Rekenkamerstap → Bool
  | .dossierBijMinister => r != .geen && (algemeenBelang || r == .jaarrekeningViaMinister)
  | .nadereInlichtingen aanleiding => r != .geen && aanleiding && (algemeenBelang || r == .jaarrekeningViaMinister)
  | .administratieonderzoek | .accountantsdossier => r == .volledig && algemeenBelang

/-- **Zij begint op het ministerie en gaat pas daarna naar het bedrijf.** Bij een klein aandelenpakket komt zij er zelf niet binnen. Verdwijnt het belang van het Rijk, dan moet de minister stoppen, maar de Rekenkamer niet. -/
theorem rekenkamerstap_volgorde (b : Bool) : (Rekenkamerstap.nadereInlichtingen false).mag .volledig b = false ∧ Rekenkamerstap.administratieonderzoek.mag .jaarrekeningViaMinister b = false ∧ (Rekenkamerstap.nadereInlichtingen true).mag .jaarrekeningViaMinister b = true ∧ Rekenkamerstap.dossierBijMinister.mag .volledig true = true ∧
    Rekenkamerstap.accountantsdossier.mag .volledig b = b ∧ Rekenkamerstap.dossierBijMinister.mag .geen b = false ∧ Rekenkamerstap.administratieonderzoek.mag .volledig true = true ∧ Toezichtstap.administratieonderzoek.mag false = false ∧ Rekenkamerstap.dossierBijMinister.mag .jaarrekeningViaMinister b = true := by cases b <;> decide

/-- Wie de Rekenkamer over haar onderzoek inlicht (art. 7.34 lid 9 en 7.35 lid 1 en 3). -/
@[artikel "7.34" 9, artikel "7.35" 2, artikel "7.35" 3]
inductive Ingelichte where
  | minister | decentraalBestuur
  deriving DecidableEq, Repr

/-- Art. 7.34 lid 9 en 7.35: wie zij inlicht. Bij lid 1 (5%) ontbreekt de verwijzing naar lid 9, want daar gaat alles al via de minister. -/
@[artikel "7.34" 9, artikel "7.35" 1, artikel "7.35" 2, artikel "7.35" 3]
def Onderzochte.inlichten : Onderzochte → List Ingelichte
  | .vennootschap a => if a.onderF then [.minister, .decentraalBestuur] else if a.reikwijdte = .volledig then [.minister] else []
  | _ => [.minister]

/-- Deelt de gemeente in de aandelen, dan hoort zij ervan, ook als de Staat alleen al de meerderheid heeft. -/
theorem inlichten_gemeente (a : Staatsaandelen) (h : a.onderF = true) : (Onderzochte.vennootschap a).inlichten = [.minister, .decentraalBestuur] ∧ (Onderzochte.vennootschap ⟨100, 51, 0⟩).inlichten = [.minister] ∧ (Onderzochte.vennootschap ⟨100, 50, 0⟩).inlichten = [] := by
  refine ⟨by simp [Onderzochte.inlichten, h], by decide, by decide⟩

/-- Art. 7.34 lid 1 en 8: een toezichthouder licht de Rekenkamer in over zijn resultaten, en geeft zijn controleprogramma's als zij erom vraagt. -/
@[artikel "7.34" 1, artikel "7.34" 8]
def toezichthouderVoldoet (ingelicht gevraagd programmasGegeven : Bool) : Bool := ingelicht && (!gevraagd || programmasGegeven)

/-! ## Waarover zij oordeelt (art. 7.25–7.27 en 7.29) -/

/-- Een onderwerp van haar oordeel. -/
@[artikel "7.25" 1, artikel "7.25" 2, artikel "7.26", artikel "7.27", artikel "7.29"]
inductive Oordeel where
  /-- Het beleid van de minister. -/
  | beleidMinister
  /-- Zijn toezicht. -/
  | toezichtMinister
  /-- Hoe de Staat zijn rol als deelnemer of aandeelhouder vervult. -/
  | rolStaat
  /-- Het beheer van publiek geld door de instelling zelf. -/
  | beheerInstelling
  /-- Hoe de instelling haar wettelijke taak uitvoert. -/
  | taakInstelling
  /-- Of het bedrijf zelf goed wordt bestuurd. -/
  | bestuurBedrijf
  deriving DecidableEq, Repr

/-- Art. 7.25 lid 1 en 2, 7.26, 7.27 en 7.29: waarover zij oordeelt. -/
@[artikel "7.25" 1, artikel "7.25" 2, artikel "7.26", artikel "7.27", artikel "7.29"]
def Onderzochte.oordelen : Onderzochte → List Oordeel
  | .ontvanger _ _ (.europees _) => [.toezichtMinister]
  | .ontvanger _ _ _ | .leverancier _ _ => [.beleidMinister, .toezichtMinister]
  | .wettelijkeTaak _ => [.beleidMinister, .toezichtMinister, .beheerInstelling, .taakInstelling]
  | .gemeenschappelijkeRegeling _ | .vennootschap _ => [.rolStaat, .beleidMinister]

/-- Art. 7.25 lid 3: bij De Nederlandsche Bank blijven de taken op grond van het EU-verdrag buiten het onderzoek. -/
@[artikel "7.25" 3]
def dnbOnderzoekbaar (taakUitEUverdrag : Bool) : Bool := !taakUitEUverdrag

/-- **De Rekenkamer volgt het geld tot in het bedrijf, maar geeft geen cijfer aan het bedrijf.** Zij oordeelt over de minister; alleen bij een wettelijke taak ook over de instelling. Het monetaire beleid van DNB is geen onderwerp. -/
theorem oordeel_overMinister (o : Onderzochte) (i : Bool) : .bestuurBedrijf ∉ o.oordelen ∧ (.taakInstelling ∈ o.oordelen ↔ ∃ x, o = .wettelijkeTaak x) ∧ (.beheerInstelling ∈ o.oordelen ↔ ∃ x, o = .wettelijkeTaak x) ∧ (.beleidMinister ∈ o.oordelen ↔ ∀ s v b, o ≠ .ontvanger s v (.europees b)) ∧
    dnbOnderzoekbaar true = false ∧ dnbOnderzoekbaar false = true ∧ toezichthouderVoldoet true true i = i ∧ toezichthouderVoldoet true false i = true ∧ toezichthouderVoldoet false true i = false := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, by cases i <;> rfl, by cases i <;> rfl, by cases i <;> rfl⟩ <;>
    (rcases o with ⟨s, v, _ | _ | _⟩ | _ | _ | _ | _ <;> simp [Onderzochte.oordelen])

end Wetgeving.Comptabiliteitswet2016
