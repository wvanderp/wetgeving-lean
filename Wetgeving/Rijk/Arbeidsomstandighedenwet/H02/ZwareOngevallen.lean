import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Behandeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# Arbeidsomstandighedenwet, art. 6 en 7: zware ongevallen met gevaarlijke stoffen

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

Welke bedrijven eronder vallen en wat zij moeten doen, staat in een algemene maatregel van bestuur. De wet zelf regelt de aanwijzing van één bedrijf en wat het publiek mag weten.
Art. 7 lid 3 sluit het tijdelijk uitstel van art. 5.1 lid 4 Wet open overheid uit; dat uitstel staat nog niet in Lean.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open WetOpenOverheid (Uitzonderingsgrond Informatiesoort)

/-! ## Wie moet maatregelen nemen? (art. 6) -/

/-- Waarom een bedrijf maatregelen tegen zware ongevallen moet nemen (art. 6). -/
@[artikel "6" 1, artikel "6" 2]
structure Stoffenbedrijf where
  /-- Lid 1 onder a: het valt in een categorie van de algemene maatregel van bestuur. -/
  inCategorie : Bool
  /-- Lid 2: Onze Minister wees het apart aan wegens bijzondere gevaren; de dag waarop dat bekend is gemaakt. -/
  aangewezen : Option Dag := none
  /-- Lid 2: de dag waarop op bezwaar en beroep is beslist; `some none`: er loopt nog een procedure, `none`: die is er niet. -/
  procedure : Option (Option Dag) := none
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenbesluit voor Stoffenbedrijf omdat "art. 6 lid 1: welke bedrijven en welke maatregelen"

/-- Art. 6 lid 2, slot: werkt de aanwijzing op dag `d`? Pas als de bezwaartermijn voorbij is of op bezwaar en beroep is beslist. -/
@[artikel "6" 2]
def Stoffenbedrijf.aanwijzingWerkt (s : Stoffenbedrijf) (d : Dag) : Bool :=
  s.aangewezen.any fun a => match s.procedure with
    | none => (Awb.art6_8_laatsteDag a).any (decide <| · < d)
    | some beslist => beslist.any (decide <| · ≤ d)

/-- Art. 6 lid 1 en 2: het bedrijf moet op dag `d` maatregelen nemen. -/
@[artikel "6" 1, artikel "6" 2]
def Stoffenbedrijf.maatregelenplicht (s : Stoffenbedrijf) (d : Dag) : Bool := s.inCategorie || s.aanwijzingWerkt d

/-- **Zolang er wordt geprocedeerd, hoeft het aangewezen bedrijf niets.** Dat wijkt af van de hoofdregel: gewoonlijk schorst bezwaar een besluit niet (art. 6:16 Awb). -/
theorem aanwijzing_geschorst (a d : Dag) (w : Bool) : (Stoffenbedrijf.mk false (some a) (some none)).maatregelenplicht d = false ∧
    Awb.art6_16_werkt w true false = w ∧ Awb.art6_16_werkt w true true = false := by
  cases w <;> exact ⟨rfl, rfl, rfl⟩

/-- Een aanwijzing van 2 maart 2026 zonder bezwaar werkt vanaf 14 april. -/
theorem aanwijzing_zesWeken : let s : Stoffenbedrijf := ⟨false, some (Datum.nr ⟨2026, 3, 2⟩), none⟩
    s.aanwijzingWerkt (Datum.nr ⟨2026, 4, 13⟩) = false ∧ s.aanwijzingWerkt (Datum.nr ⟨2026, 4, 14⟩) = true := by decide +kernel

/-! ## Wat het publiek mag weten (art. 7) -/

/-- Een reden om gegevens over een zwaar ongeval niet te geven, met de extra eis die art. 7 stelt. -/
@[artikel "7" 2, artikel "7" 4, artikel "7" 5, artikel "7" 6]
structure Terughouding where
  grond : Uitzonderingsgrond
  /-- Lid 2 onder b en lid 5: het gaat om het voorkomen van sabotage. -/
  sabotage : Bool := false
  /-- Lid 4: de gegevens hebben een vertrouwelijk karakter. -/
  vertrouwelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7 lid 2: bij het uit eigen beweging verstrekken gelden de gronden van art. 5.1 lid 1 Wet open overheid, en van lid 2 alleen e (levenssfeer) en h (beveiliging, voor zover het om
sabotage gaat). -/
@[artikel "7" 2]
def Terughouding.geldtUitEigenBeweging (t : Terughouding) : Bool :=
  t.grond.lid == 1 || t.grond == .levenssfeer || (t.grond == .beveiliging && t.sabotage)

/-- Art. 7 lid 4–6: op verzoek gelden meer gronden, maar b (economische belangen) alleen bij vertrouwelijke gegevens, h alleen bij sabotage en lid 5 (onevenredige benadeling) niet. -/
@[artikel "7" 4, artikel "7" 5, artikel "7" 6]
def Terughouding.geldtOpVerzoek (t : Terughouding) : Bool :=
  match t.grond with
  | .economischeBelangen _ => t.vertrouwelijk
  | .beveiliging => t.sabotage
  | .onevenredigeBenadeling _ => false
  | _ => true

/-- Art. 7 lid 1 en 2 met art. 5.1 Wet open overheid: mag de toezichthouder deze informatie achterhouden? -/
@[artikel "7" 1, artikel "7" 2, artikel "7" 4, artikel "7" 5, artikel "7" 6]
def Terughouding.magWeigeren (t : Terughouding) (opVerzoek : Bool) (s : Informatiesoort) (openbaarheidWeegtOp : Bool) : Bool :=
  (if opVerzoek then t.geldtOpVerzoek else t.geldtUitEigenBeweging) && t.grond.magWeigeren s openbaarheidWeegtOp

/-- **Over gevaarlijke stoffen kan de overheid nooit méér verzwijgen dan de Wet open overheid toestaat**, wel minder. -/
theorem art7_nooitGeheimer (t : Terughouding) (v : Bool) (s : Informatiesoort) (w : Bool) (h : t.magWeigeren v s w = true) : t.grond.magWeigeren s w = true := by
  simp only [Terughouding.magWeigeren, Bool.and_eq_true] at h; exact h.2

/-- **De restgrond "onevenredige benadeling" doet hier niet mee.** Een chemisch bedrijf kan niet volstaan met de klacht dat openbaarheid slecht voor de naam is. -/
theorem art7_geenRestgrond (u sab ver v : Bool) (s : Informatiesoort) (w : Bool) : (Terughouding.mk (.onevenredigeBenadeling u) sab ver).magWeigeren v s w = false := by
  cases v <;> simp [Terughouding.magWeigeren, Terughouding.geldtOpVerzoek, Terughouding.geldtUitEigenBeweging, Uitzonderingsgrond.lid]

/-- De beveiliging van een bedrijf telt alleen als het om sabotage gaat; de privacy van een persoon telt altijd. -/
theorem art7_sabotage (v : Bool) (ver : Bool) : (Terughouding.mk .beveiliging false ver).magWeigeren v .gewoon false = false ∧
    (Terughouding.mk .levenssfeer false ver).magWeigeren v .gewoon false = true := by cases v <;> cases ver <;> decide

/-- **De Wet open overheid laat art. 7 voorgaan.** Haar bijlage noemt van deze wet art. 7 en 26. -/
theorem art7_inBijlage : WetOpenOverheid.bijlageVan "Arbeidsomstandighedenwet" = ["de artikelen 7 en 26"] := by decide +kernel

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een bedrijf uit een aangewezen categorie heeft de plicht altijd, een apart aangewezen bedrijf zodra de aanwijzing werkt, en elk ander bedrijf niet. -/
theorem maatregelenplicht_wie (d : Dag) (s : Stoffenbedrijf) : { s with inCategorie := true }.maatregelenplicht d = true ∧ { s with inCategorie := false }.maatregelenplicht d = s.aanwijzingWerkt d ∧
    (Stoffenbedrijf.mk false none none).maatregelenplicht d = false := by simp [Stoffenbedrijf.maatregelenplicht, Stoffenbedrijf.aanwijzingWerkt]

/-- Is op het bezwaar beslist, dan werkt de aanwijzing vanaf die dag. -/
theorem aanwijzing_naBeslissing (a b d : Nat) : (Stoffenbedrijf.mk false (some a) (some (some b))).aanwijzingWerkt d = decide (b ≤ d) := rfl

/-- Welke gronden bij gewone informatie overblijven als de openbaarheid niet opweegt, uit eigen beweging en op verzoek. -/
theorem art7_gronden (sab ver : Bool) : let t (g : Uitzonderingsgrond) : Terughouding := ⟨g, sab, ver⟩
    [t .veiligheidStaat, t .levenssfeer, t .beveiliging, t (.economischeBelangen false), t .toezicht].map (·.magWeigeren false .gewoon false) = [true, true, sab, false, false] ∧
    [t .veiligheidStaat, t .levenssfeer, t .beveiliging, t (.economischeBelangen false), t .toezicht].map (·.magWeigeren true .gewoon false) = [true, true, sab, ver, true] := by
  cases sab <;> cases ver <;> decide

end Wetgeving.Arbeidsomstandighedenwet
