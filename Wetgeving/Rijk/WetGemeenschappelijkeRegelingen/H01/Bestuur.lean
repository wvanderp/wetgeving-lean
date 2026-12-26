import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Wet gemeenschappelijke regelingen, art. 12–15: wie in het bestuur zit

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Deze artikelen gelden in alle hoofdstukken (art. 41, 50a, 52, 62, 74, 84 en 126). De namen zijn die van de gemeente.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Het algemeen bestuur (art. 13 en 15) -/

/-- Wat iemand bij een deelnemende gemeente is. -/
@[artikel "13" 1, artikel "13" 6, artikel "14a" 1]
inductive Hoedanigheid where
  | raadslid
  /-- Voorzitter van de raad, en lid van het college. -/
  | burgemeester
  | wethouder
  | gemeentesecretaris
  | ander
  deriving DecidableEq, Repr

/-- Art. 13 lid 1, 6, 7 en 10 en art. 15: wie in het algemeen bestuur of het gemeenschappelijk orgaan kan zitten. Troffen alleen raden de regeling, dan kan hun voorzitter niet. -/
@[artikel "13" 1, artikel "13" 6, artikel "13" 7, artikel "13" 10, artikel "15"]
def Getroffen.magLidZijn : Getroffen → Hoedanigheid → Bool
  | .alleenRaden, k => k == .raadslid
  | .medeRaden, k => k == .raadslid || k == .burgemeester || k == .wethouder
  | .alleenColleges, k | .collegesEnBurgemeesters, k => k == .burgemeester || k == .wethouder
  | .alleenBurgemeesters, k => k == .burgemeester

/-- **Een burgemeester kan in elk bestuur zitten, behalve als alleen de raden de regeling troffen**; een raadslid juist alleen als er raden meedoen. -/
theorem magLidZijn_tabel (g : Getroffen) : (g.magLidZijn .burgemeester = true ↔ g ≠ .alleenRaden) ∧ (g.magLidZijn .raadslid = true ↔ g = .alleenRaden ∨ g = .medeRaden) ∧
    (g.magLidZijn .wethouder = true ↔ g ≠ .alleenRaden ∧ g ≠ .alleenBurgemeesters) ∧ g.magLidZijn .gemeentesecretaris = false ∧ g.magLidZijn .ander = false := by cases g <;> decide

/-- Art. 13 lid 1, 6 en 10: wie de leden aanwijst. `none`: niemand, de burgemeesters zijn het zelf (lid 7 en 10 onder b). -/
@[artikel "13" 1, artikel "13" 6, artikel "13" 7, artikel "13" 10]
def Getroffen.aanwijzer (g : Getroffen) (k : Hoedanigheid) : Option Orgaan :=
  match g with
  | .alleenRaden | .medeRaden => some .vertegenwoordiging
  | .alleenColleges => some .college
  | .collegesEnBurgemeesters => if k == .burgemeester then none else some .college
  | .alleenBurgemeesters => none

/-- **Doet de raad mee, dan wijst hij ook de wethouder aan**, niet het college. -/
theorem wethouder_doorRaad : Getroffen.medeRaden.aanwijzer .wethouder = some .vertegenwoordiging ∧ Getroffen.alleenColleges.aanwijzer .wethouder = some .college ∧
    Getroffen.collegesEnBurgemeesters.aanwijzer .wethouder = some .college ∧ Getroffen.collegesEnBurgemeesters.aanwijzer .burgemeester = none ∧
    (∀ k, Getroffen.alleenBurgemeesters.aanwijzer k = none) ∧ ∀ k, Getroffen.alleenRaden.aanwijzer k = some .vertegenwoordiging :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Art. 13 lid 2 en 14a lid 2: het lidmaatschap eindigt van rechtswege als iemand niet meer is waarvoor hij is aangewezen. `nog`: wat hij op die dag nog is. -/
@[artikel "13" 2, artikel "14a" 2]
def lidmaatschapEindigt (aangewezenAls : Hoedanigheid) (nog : List Hoedanigheid) : Bool := !nog.contains aangewezenAls

/-- **Een raadslid dat wethouder wordt, verliest zijn plaats**, ook al mogen wethouders er zitten. De raad moet hem opnieuw aanwijzen. -/
theorem lidmaatschap_overstap : lidmaatschapEindigt .raadslid [.wethouder] = true ∧ Getroffen.medeRaden.magLidZijn .wethouder = true ∧
    ∀ k l, lidmaatschapEindigt k (k :: l) = false := ⟨by decide, by decide, fun k l => by simp [lidmaatschapEindigt]⟩

/-- Hoe de regeling de zetels en stemmen verdeelt (art. 13 lid 3–5, 7 en 8). -/
@[artikel "13" 3, artikel "13" 4, artikel "13" 5, artikel "13" 7, artikel "13" 8]
structure Zetelverdeling where
  getroffen : Getroffen
  /-- Per deelnemende gemeente: het aantal leden dat zij aanwijst, en de stemmen per lid (lid 4 onder a en b). -/
  perGemeente : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Hoeveel gemeenten leden hebben. -/
@[artikel "13" 5, artikel "13" 8]
def Zetelverdeling.metLeden (z : Zetelverdeling) : Nat := (z.perGemeente.filter (0 < ·.1)).length

/-- Art. 13 lid 5 onder a en 8 onder a: niet elke gemeente hoeft leden te hebben, maar bij raden en colleges "ten minste twee". Voor burgemeesters noemt lid 8 dat minimum niet. Elk lid heeft
minstens één stem. -/
@[artikel "13" 3, artikel "13" 4, artikel "13" 5, artikel "13" 7, artikel "13" 8]
def Zetelverdeling.toegestaan (z : Zetelverdeling) : Bool :=
  decide ((if z.getroffen == .alleenBurgemeesters then 1 else 2) ≤ z.metLeden) && z.perGemeente.all fun (leden, stemmen) => leden == 0 || decide (1 ≤ stemmen)

/-- **Eén gemeente kan het algemeen bestuur niet alleen bezetten, één burgemeester wel.** Ongelijke aantallen en meer stemmen per lid mogen. -/
theorem zetels_minimum : (Zetelverdeling.mk .medeRaden [(3, 1), (0, 1), (0, 1)]).toegestaan = false ∧ (Zetelverdeling.mk .medeRaden [(3, 1), (1, 2), (0, 1)]).toegestaan = true ∧
    (Zetelverdeling.mk .alleenBurgemeesters [(1, 1), (0, 1), (0, 1)]).toegestaan = true ∧ (Zetelverdeling.mk .alleenBurgemeesters [(0, 1)]).toegestaan = false ∧
    (Zetelverdeling.mk .alleenColleges [(1, 0), (1, 1)]).toegestaan = false := by decide

/-- Het aantal leden en het aantal stemmen in het algemeen bestuur. -/
@[artikel "13" 3, artikel "13" 4]
def Zetelverdeling.leden (z : Zetelverdeling) : Nat := (z.perGemeente.map (·.1)).sum

@[inherit_doc Zetelverdeling.leden, artikel "13" 4]
def Zetelverdeling.stemmen (z : Zetelverdeling) : Nat := (z.perGemeente.map fun (l, s) => l * s).sum

/-- Met meervoudig stemrecht kan een kleinere delegatie de meeste stemmen hebben. -/
theorem stemmen_meervoudig : let z : Zetelverdeling := ⟨.medeRaden, [(3, 1), (2, 2)]⟩
    z.toegestaan = true ∧ z.leden = 5 ∧ z.stemmen = 7 := by decide

/-! ## De voorzitter en het dagelijks bestuur (art. 12 lid 3, 13 lid 9 en 14) -/

/-- Een lid van het dagelijks bestuur (art. 14). -/
@[artikel "14" 1, artikel "14" 2]
structure Bestuurder where
  /-- De gemeente waar hij vandaan komt, als nummer. -/
  gemeente : Nat
  /-- Lid 1 en 2: hij zit in het algemeen bestuur. -/
  uitAlgemeenBestuur : Bool := true
  deriving DecidableEq, Repr

/-- Het dagelijks bestuur, met de grootte van het algemeen bestuur (art. 14). -/
@[artikel "12" 3, artikel "13" 9, artikel "14" 1, artikel "14" 2, artikel "14" 3]
structure DagelijksBestuur where
  /-- Art. 12 lid 3: de voorzitter van het openbaar lichaam is dezelfde persoon als die van beide besturen. -/
  voorzitter : Bestuurder
  /-- Aangewezen door het algemeen bestuur. -/
  overigen : List Bestuurder
  /-- Het aantal leden van het algemeen bestuur. -/
  algemeenBestuur : Nat
  /-- Lid 2: de aard van de regeling geeft aanleiding om buiten het algemeen bestuur te zoeken (oordeel). -/
  aardVanRegeling : Bool := false
  /-- Lid 3: de regeling is alleen door burgemeesters getroffen; het aantal deelnemende gemeenten. -/
  burgemeesters : Option Nat := none
  deriving DecidableEq, Repr

namespace DagelijksBestuur

/-- Alle leden, met de voorzitter. -/
@[artikel "14" 1]
def leden (b : DagelijksBestuur) : List Bestuurder := b.voorzitter :: b.overigen

/-- Leden van buiten het algemeen bestuur (art. 14 lid 2). -/
@[artikel "14" 2]
def buiten (b : DagelijksBestuur) : Nat := (b.leden.filter (!·.uitAlgemeenBestuur)).length

/-- Leden die ook in het algemeen bestuur zitten. -/
@[artikel "14" 3]
def binnen (b : DagelijksBestuur) : Nat := (b.leden.filter (·.uitAlgemeenBestuur)).length

/-- Art. 14 lid 1: de voorzitter "en twee of meer andere leden", niet allen uit dezelfde gemeente. -/
@[artikel "14" 1]
def grootEnGemengd (b : DagelijksBestuur) : Bool := decide (2 ≤ b.overigen.length) && b.overigen.any (·.gemeente != b.voorzitter.gemeente)

/-- Art. 13 lid 9 en 14 lid 2: de voorzitter komt uit het algemeen bestuur; anderen kunnen van buiten komen, als de aard van de regeling dat vraagt en zij "nimmer de meerderheid" zijn. -/
@[artikel "13" 9, artikel "14" 2]
def vanBuitenBeperkt (b : DagelijksBestuur) : Bool := b.voorzitter.uitAlgemeenBestuur && (b.buiten == 0 || (b.aardVanRegeling && decide (2 * b.buiten ≤ b.leden.length)))

/-- Art. 14 lid 3: het dagelijks bestuur is nooit de meerderheid van het algemeen bestuur, "tenzij" burgemeesters met minder dan zes gemeenten de regeling troffen. -/
@[artikel "14" 3]
def geenMeerderheid (b : DagelijksBestuur) : Bool := b.burgemeesters.any (decide <| · < 6) || decide (2 * b.binnen ≤ b.algemeenBestuur)

/-- Art. 14: het dagelijks bestuur is goed samengesteld. -/
@[artikel "14" 1, artikel "14" 2, artikel "14" 3]
def inOrde (b : DagelijksBestuur) : Bool := b.grootEnGemengd && b.vanBuitenBeperkt && b.geenMeerderheid

theorem binnen_buiten (b : DagelijksBestuur) : b.binnen + b.buiten = b.overigen.length + 1 := by
  have h : ∀ l : List Bestuurder, (l.filter (·.uitAlgemeenBestuur)).length + (l.filter (!·.uitAlgemeenBestuur)).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => cases ha : a.uitAlgemeenBestuur <;> simp [List.filter, ha] <;> omega
  simpa [binnen, buiten, leden] using h b.leden

/-- **Een algemeen bestuur heeft minstens zes leden, tenzij er bestuurders van buiten komen.** Het dagelijks bestuur telt er minstens drie, en mag niet de meerderheid zijn. Met één bestuurder van
buiten zijn vier genoeg. -/
theorem algemeenBestuur_minstens (b : DagelijksBestuur) (h : b.inOrde = true) (hb : b.burgemeesters = none) : 4 ≤ b.algemeenBestuur ∧ (b.buiten = 0 → 6 ≤ b.algemeenBestuur) := by
  have hs := b.binnen_buiten
  simp only [inOrde, grootEnGemengd, vanBuitenBeperkt, geenMeerderheid, hb, Option.any_none, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, leden,
    List.length_cons] at h
  obtain ⟨⟨⟨h1, _⟩, _, h2⟩, h3⟩ := h
  constructor
  · rcases h2 with h2 | ⟨_, h2⟩
    · omega
    · have h2 := of_decide_eq_true h2; omega
  · intro h0; omega

/-- **Vijf burgemeesters kunnen allen tegelijk het dagelijks bestuur vormen, zes niet.** -/
theorem burgemeesters_uitzondering : let b : DagelijksBestuur := ⟨⟨1, true⟩, [⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩], 5, false, some 5⟩
    b.inOrde = true ∧ { b with burgemeesters := some 6, algemeenBestuur := 6 }.inOrde = false ∧ { b with burgemeesters := none }.inOrde = false := by decide

/-- Elke eis telt: genoeg leden, uit meer gemeenten, een voorzitter van binnen, een reden voor buitenstaanders en niet te veel van hen, en een groot genoeg algemeen bestuur. -/
theorem elkeEis : let b : DagelijksBestuur := ⟨⟨1, true⟩, [⟨2, true⟩, ⟨1, false⟩], 4, true, none⟩
    b.inOrde = true ∧ { b with overigen := [⟨2, true⟩] }.inOrde = false ∧ { b with overigen := [⟨1, true⟩, ⟨1, false⟩] }.inOrde = false ∧ { b with voorzitter := ⟨1, false⟩, overigen := [⟨2, true⟩, ⟨3, true⟩, ⟨3, true⟩], algemeenBestuur := 9 }.inOrde = false ∧
    { b with aardVanRegeling := false }.inOrde = false ∧ { b with overigen := [⟨2, false⟩, ⟨1, false⟩] }.inOrde = false ∧ { b with algemeenBestuur := 3 }.inOrde = false := by decide

/-- Precies de helft is nog geen meerderheid: twee van de vier leden mogen van buiten komen, en drie van de zes leden van het algemeen bestuur in het dagelijks bestuur zitten. -/
theorem precies_deHelft : (DagelijksBestuur.mk ⟨1, true⟩ [⟨2, true⟩, ⟨3, false⟩, ⟨4, false⟩] 4 true none).inOrde = true ∧ (DagelijksBestuur.mk ⟨1, true⟩ [⟨2, true⟩, ⟨2, true⟩] 6 false none).inOrde = true ∧
    (DagelijksBestuur.mk ⟨1, true⟩ [⟨2, true⟩, ⟨2, true⟩] 5 false none).inOrde = false := by decide

end DagelijksBestuur

/-! ## De bedrijfsvoeringsorganisatie (art. 14a) -/

/-- Art. 14a lid 1: wie in het bestuur van een bedrijfsvoeringsorganisatie kan zitten: collegeleden, en de gemeentesecretaris als de regeling alleen over opleiding en vorming van ambtenaren gaat
en dat bepaalt. -/
@[artikel "14a" 1]
def magInBestuurOrganisatie (alleenOpleiding regelingLaatSecretarisToe : Bool) (k : Hoedanigheid) : Bool :=
  Getroffen.alleenColleges.magLidZijn k || (k == .gemeentesecretaris && alleenOpleiding && regelingLaatSecretarisToe)

/-- **De gemeentesecretaris kan alleen bij een opleidingsinstituut meebesturen**, en verliest die plaats zodra hij geen secretaris meer is. -/
theorem secretaris_inBestuur (a b : Bool) : magInBestuurOrganisatie a b .gemeentesecretaris = (a && b) ∧ magInBestuurOrganisatie a b .wethouder = true ∧
    magInBestuurOrganisatie a b .raadslid = false ∧ lidmaatschapEindigt .gemeentesecretaris [.ander] = true := by cases a <;> cases b <;> decide

end Wetgeving.WetGemeenschappelijkeRegelingen
