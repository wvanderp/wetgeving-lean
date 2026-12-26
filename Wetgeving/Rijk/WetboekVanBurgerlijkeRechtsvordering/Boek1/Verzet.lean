import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Rechtsmiddelen

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 143–145: verzet tegen een verstekvonnis

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

open AlgemeneTermijnenwet (einddag)

/-- Wat de veroordeelde met het verstekvonnis in aanraking brengt (art. 143 lid 2 en 3). -/
@[artikel "143" 2, artikel "143" 3]
inductive Verzetfeit where
  /-- Het vonnis, of een akte ter uitvoering ervan, is aan hem in persoon betekend. -/
  | betekendInPersoon
  /-- Betekend, maar niet aan hem in persoon, zoals aan een huisgenoot. -/
  | betekendAnders
  /-- Hij doet iets waaruit noodzakelijk volgt dat hij het vonnis of de tenuitvoerlegging kent. -/
  | daadVanBekendheid
  /-- Het vonnis is ten uitvoer gelegd (art. 144). -/
  | tenUitvoerGelegd
  deriving DecidableEq, Repr

/-- Art. 143 lid 2 en 3: begint de verzettermijn hierdoor? -/
@[artikel "143" 2, artikel "143" 3]
def Verzetfeit.begint : Verzetfeit → Bool
  | .betekendAnders => false
  | _ => true

/-- Art. 143 lid 2: vier weken, of acht als op dat moment alleen een woonplaats of verblijf buiten Nederland bekend was. Lid 2 noemt de acht weken
alleen bij de betekening en de daad; bij lid 3 rekenen wij daarom met vier. -/
@[artikel "143" 2, artikel "143" 3]
def Verzetfeit.weken (f : Verzetfeit) (alleenBuitenlandBekend : Bool) : Nat := if alleenBuitenlandBekend && f != .tenUitvoerGelegd then 8 else 4

/-- Art. 143 lid 2 en 3: de laatste dag voor verzet. Bij lid 3 telt de dag van de tenuitvoerlegging zelf mee: de termijn "vangt aan op de dag
waarop" dat gebeurde. `none`: de termijn loopt nog niet. -/
@[artikel "143" 2, artikel "143" 3]
def Verzetfeit.uiterlijk (f : Verzetfeit) (dag : Dag) (alleenBuitenlandBekend : Bool := false) : Option Dag :=
  if f.begint then einddag (if f = .tenUitvoerGelegd then dag - 1 else dag) (.weken (f.weken alleenBuitenlandBekend)) else none

/-- Een veroordeelde die verzet wil doen (art. 143 lid 1 en 4). -/
@[artikel "143" 1, artikel "143" 4]
structure Verzet where
  verstekGedaagde : Bool
  berust : Bool := false
  /-- Het eerste feit dat de termijn liet beginnen, met zijn dag. -/
  feit : Option (Verzetfeit × Dag) := none
  alleenBuitenlandBekend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 143: kan hij op deze dag nog in verzet? -/
@[artikel "143" 1, artikel "143" 2, artikel "143" 3, artikel "143" 4]
def Verzet.kan (v : Verzet) (op : Dag) : Bool :=
  v.verstekGedaagde && !v.berust && v.feit.all fun (f, d) => (f.uiterlijk d v.alleenBuitenlandBekend).all fun e => decide (op ≤ e)

/-- **Een vonnis in de brievenbus zet de klok niet in gang.** Zolang het vonnis niet in persoon is betekend, de veroordeelde niets van zijn
kennis laat blijken en er niets is geëxecuteerd, kan hij nog jaren later in verzet. -/
theorem art143_brievenbus (v : Verzet) (d op : Dag) (h : v.verstekGedaagde = true) (hb : v.berust = false)
    (hf : v.feit = some (.betekendAnders, d)) : v.kan op = true := by simp [Verzet.kan, h, hb, hf, Verzetfeit.uiterlijk, Verzetfeit.begint]

/-- **Tenuitvoerlegging geeft een dag minder dan betekening.** Op dinsdag 1 september 2026 betekend: tot en met dinsdag 29 september. Op die dag ten
uitvoer gelegd: tot en met maandag 28 september. Woonde hij bekend in het buitenland: tot en met 27 oktober. -/
theorem art143_eenDagMinder :
    Verzetfeit.betekendInPersoon.uiterlijk (Datum.nr ⟨2026, 9, 1⟩) = some (Datum.nr ⟨2026, 9, 29⟩) ∧
    Verzetfeit.tenUitvoerGelegd.uiterlijk (Datum.nr ⟨2026, 9, 1⟩) = some (Datum.nr ⟨2026, 9, 28⟩) ∧
    Verzetfeit.betekendInPersoon.uiterlijk (Datum.nr ⟨2026, 9, 1⟩) true = some (Datum.nr ⟨2026, 10, 27⟩) := by decide +kernel

/-- Voor wie in het buitenland woont, geeft lid 3 geen extra tijd: hij heeft na de tenuitvoerlegging even lang als ieder ander. -/
theorem art143_lid3_buitenland (d : Dag) : Verzetfeit.tenUitvoerGelegd.uiterlijk d true = Verzetfeit.tenUitvoerGelegd.uiterlijk d false := rfl

/-- **Wie in het vonnis berust, kan niet meer terug**, ook niet binnen de termijn (lid 4). -/
theorem art143_berust (v : Verzet) (h : v.berust = true) (op : Dag) : v.kan op = false := by simp [Verzet.kan, h]

/-- Art. 145: tijdig en juist gedaan verzet schorst de tenuitvoerlegging, tenzij het vonnis uitvoerbaar bij voorraad is. -/
@[artikel "145"]
def Verzet.schorst (v : Verzet) (op : Dag) (juisteWijze uitvoerbaarBijVoorraad : Bool) : Bool := v.kan op && juisteWijze && !uitvoerbaarBijVoorraad

/-- **Verzet houdt de deurwaarder alleen tegen als het vonnis niet uitvoerbaar bij voorraad is.** -/
theorem art145_bijVoorraad (v : Verzet) (op : Dag) (j : Bool) : v.schorst op j true = false ∧ v.schorst op true false = v.kan op := by
  simp [Verzet.schorst]

/-- **Wie niet kwam, heeft alleen verzet.** Hoger beroep (art. 335 lid 1) en cassatie (art. 401b lid 1) staan voor hem niet open. -/
theorem verstek_alleenVerzet (a : Appel) (c : Cassatieberoep) (ha : a.verstekGedaagde = true) (h2 : a.art140MetZekerheid = false)
    (hc : c.nietVerschenen = true) (op : Dag) :
    a.staatOpen = false ∧ c.staatOpen = false ∧ Verzet.kan { verstekGedaagde := a.verstekGedaagde } op = true := by
  simp [Appel.staatOpen, Cassatieberoep.staatOpen, Verzet.kan, ha, h2, hc]

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
