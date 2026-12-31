import Wetgeving.Gemeente.Nissewaard.CollectieveFestiviteitenNissewaard.H01.Aanwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Aanwijzingsbesluiten collectieve festiviteiten Nissewaard 2025, 2026 en 2027

Besluiten van het college op grond van APV 4:2 lid 1:

* 2025: CVDR726038/1, van 22 oktober 2024 (Gemeenteblad 2024, 456771, 31 oktober 2024);
* 2026: CVDR747819/1, van 18 november 2025 (Gemeenteblad 2025, 512068, 26 november 2025);
* 2027: CVDR769033/1, van 3 november 2026 (Gemeenteblad 2026, 524460, 12 november 2026).

Elk besluit geldt voor één kalenderjaar; `Besluit.aangewezen` kijkt naar de dag zelf. Art. 2 is in alle drie gelijk; zie `art2_bereik`.
-/

namespace Wetgeving.CollectieveFestiviteitenNissewaard

private def geervlietHeenvliet : Gebied := .kernen [.geervliet, .heenvliet]
private def spijkenisse : Gebied := .kernen [.spijkenisse]

/-- Art. 1 en 3 van het besluit voor 2025, met de weekdagen zoals zij in de tabel staan. -/
@[artikel "1", artikel "3"]
def art1_besluit2025 : Besluit where
  jaar := 2025
  bekendgemaakt := ⟨2024, 10, 31⟩
  looptijd := ⟨⟨2025, 1, 1⟩, some ⟨2025, 12, 31⟩⟩
  tijdvakken :=
    [⟨"Nieuwjaarsnacht", ⟨2025, 1, 1⟩, 0, 2, .heleGemeente, some .maandag⟩,
     ⟨"Koningsnacht", ⟨2025, 4, 26⟩, 20, 24, .heleGemeente, some .vrijdag⟩,
     ⟨"Bevrijdingsdag", ⟨2025, 5, 5⟩, 13, 24, .heleGemeente, some .maandag⟩,
     ⟨"Paardenmarkt", ⟨2025, 6, 6⟩, 20, 24, geervlietHeenvliet, some .vrijdag⟩,
     ⟨"Paardenmarkt", ⟨2025, 6, 7⟩, 7, 24, geervlietHeenvliet, some .zaterdag⟩,
     ⟨"Paardenmarkt", ⟨2025, 6, 8⟩, 13, 24, geervlietHeenvliet, some .zondag⟩,
     ⟨"Paardenmarkt", ⟨2025, 6, 9⟩, 7, 24, geervlietHeenvliet, some .maandag⟩,
     ⟨"Spijkenisse Festival", ⟨2025, 8, 29⟩, 19, 24, spijkenisse, some .vrijdag⟩,
     ⟨"Spijkenisse Festival", ⟨2025, 8, 30⟩, 0, 3, spijkenisse, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2025, 8, 30⟩, 7, 24, spijkenisse, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2025, 8, 31⟩, 0, 3, spijkenisse, some .zondag⟩,
     ⟨"Spijkenisse Festival", ⟨2025, 8, 31⟩, 13, 24, spijkenisse, some .zondag⟩,
     ⟨"Oudejaarsavond", ⟨2025, 12, 31⟩, 20, 24, .heleGemeente, some .zaterdag⟩]

/-- Art. 1 en 3 van het besluit voor 2026. -/
@[artikel "1", artikel "3"]
def art1_besluit2026 : Besluit where
  jaar := 2026
  bekendgemaakt := ⟨2025, 11, 26⟩
  looptijd := ⟨⟨2026, 1, 1⟩, some ⟨2026, 12, 31⟩⟩
  tijdvakken :=
    [⟨"Nieuwjaarsnacht", ⟨2026, 1, 1⟩, 0, 2, .heleGemeente, some .donderdag⟩,
     ⟨"Koningsnacht", ⟨2026, 4, 26⟩, 20, 24, .heleGemeente, some .zondag⟩,
     ⟨"Bevrijdingsdag", ⟨2026, 5, 5⟩, 13, 24, .heleGemeente, some .maandag⟩,
     ⟨"Paardenmarkt", ⟨2026, 5, 22⟩, 20, 24, geervlietHeenvliet, some .vrijdag⟩,
     ⟨"Paardenmarkt", ⟨2026, 5, 23⟩, 7, 24, geervlietHeenvliet, some .zaterdag⟩,
     ⟨"Paardenmarkt", ⟨2026, 5, 24⟩, 13, 24, geervlietHeenvliet, some .zondag⟩,
     ⟨"Paardenmarkt", ⟨2026, 5, 25⟩, 7, 24, geervlietHeenvliet, some .maandag⟩,
     ⟨"Spijkenisse Festival", ⟨2026, 8, 28⟩, 19, 24, spijkenisse, some .vrijdag⟩,
     ⟨"Spijkenisse Festival", ⟨2026, 8, 29⟩, 0, 3, spijkenisse, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2026, 8, 29⟩, 7, 24, spijkenisse, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2026, 8, 30⟩, 0, 3, spijkenisse, some .zondag⟩,
     ⟨"Spijkenisse Festival", ⟨2026, 8, 30⟩, 13, 24, spijkenisse, some .zondag⟩,
     ⟨"Oudejaarsavond", ⟨2026, 12, 31⟩, 20, 24, .heleGemeente, some .donderdag⟩]

/-- Art. 1 en 3 van het besluit voor 2027. De Nieuwjaarsnacht loopt nu tot 04.00 uur. -/
@[artikel "1", artikel "3"]
def art1_besluit2027 : Besluit where
  jaar := 2027
  bekendgemaakt := ⟨2026, 11, 12⟩
  looptijd := ⟨⟨2027, 1, 1⟩, some ⟨2027, 12, 31⟩⟩
  tijdvakken :=
    [⟨"Nieuwjaarsnacht", ⟨2027, 1, 1⟩, 0, 4, .heleGemeente, some .vrijdag⟩,
     ⟨"Koningsnacht", ⟨2027, 4, 26⟩, 20, 24, .heleGemeente, some .maandag⟩,
     ⟨"Bevrijdingsdag", ⟨2027, 5, 5⟩, 13, 24, .heleGemeente, some .woensdag⟩,
     ⟨"Paardenmarkt", ⟨2027, 5, 14⟩, 20, 24, geervlietHeenvliet, some .vrijdag⟩,
     ⟨"Paardenmarkt", ⟨2027, 5, 15⟩, 7, 24, geervlietHeenvliet, some .zaterdag⟩,
     ⟨"Paardenmarkt", ⟨2027, 5, 16⟩, 13, 24, geervlietHeenvliet, some .zondag⟩,
     ⟨"Paardenmarkt", ⟨2027, 5, 17⟩, 7, 24, geervlietHeenvliet, some .maandag⟩,
     ⟨"Spijkenisse Festival", ⟨2027, 8, 27⟩, 19, 24, spijkenisse, some .vrijdag⟩,
     ⟨"Spijkenisse Festival", ⟨2027, 8, 28⟩, 0, 3, spijkenisse, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2027, 8, 28⟩, 7, 24, spijkenisse, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2027, 8, 29⟩, 0, 3, spijkenisse, some .zondag⟩,
     ⟨"Spijkenisse Festival", ⟨2027, 8, 29⟩, 13, 24, spijkenisse, some .zondag⟩,
     ⟨"Oudejaarsavond", ⟨2027, 12, 31⟩, 20, 24, .heleGemeente, some .vrijdag⟩]

/-- De uitgewerkte besluiten, op volgorde. Die voor 2021, 2022 en 2023 staan niet in Lean. -/
def besluiten : List Besluit :=
  [art1_besluit2020, art1_besluit2024, art1_besluit2025, art1_besluit2026, art1_besluit2027]

/-- Sinds 2024 is er voor elk jaar precies één besluit. Tot en met 31 december 2026 is dat het besluit voor 2026; op 1 januari
2027 neemt dat voor 2027 het over. -/
theorem besluiten_perDag :
    besluiten.filter (·.looptijd.geldtOp ⟨2026, 1, 1⟩) = [art1_besluit2026] ∧
    besluiten.filter (·.looptijd.geldtOp ⟨2026, 12, 31⟩) = [art1_besluit2026] ∧
    besluiten.filter (·.looptijd.geldtOp ⟨2027, 1, 1⟩) = [art1_besluit2027] ∧
    besluiten.filter (·.looptijd.geldtOp ⟨2028, 1, 1⟩) = [] := by decide +kernel

/-- Alleen het besluit voor 2020 is te laat bekendgemaakt (APV 4:2 lid 4). -/
theorem besluiten_teLaat : (besluiten.filter (!·.tijdigBekendgemaakt)).map (·.jaar) = [2020] := by decide +kernel

/-- Elke dag bestaat en ligt in het jaar van het besluit. -/
theorem besluiten_datumsInJaar :
    besluiten.all (fun b => b.tijdvakken.all fun t => t.datum.geldig && t.datum.jaar == b.jaar) = true := by decide +kernel

/-- De dagen waarbij de tabel een verkeerde weekdag noemt. -/
def Besluit.verkeerdeWeekdagen (b : Besluit) : List Datum :=
  (b.tijdvakken.filter fun t => t.vermeldeWeekdag.any (· != Kalender.weekdag t.datum.nr)).map (·.datum)

/-- **Bevinding.** In 2025 zijn drie weekdagen verkeerd (1 januari, 26 april en 31 december), in 2026 één (5 mei is een dinsdag). In
2027 klopt alles. Wij volgen de datum. -/
theorem verkeerdeWeekdagen_sinds2025 :
    art1_besluit2025.verkeerdeWeekdagen = [⟨2025, 1, 1⟩, ⟨2025, 4, 26⟩, ⟨2025, 12, 31⟩] ∧
    art1_besluit2026.verkeerdeWeekdagen = [⟨2026, 5, 5⟩] ∧ art1_besluit2027.verkeerdeWeekdagen = [] := by decide +kernel

/-- De avond die het besluit als Koningsnacht aanwijst, is die voor Koningsdag. -/
def Besluit.koningsnachtKlopt (b : Besluit) : Bool :=
  (b.tijdvakken.filter fun t => t.festiviteit == "Koningsnacht" && t.vanUur == 20).all
    fun t => t.datum.nr + 1 == (AlgemeneTermijnenwet.koningsdag b.jaar).nr

/-- **Bevinding.** In 2025 was Koningsdag op zaterdag 26 april, omdat 27 april een zondag was. Het besluit wees toch de avond van 26 april
aan, dus na Koningsdag. In de echte Koningsnacht, vrijdag 25 april, golden de gewone geluidsnormen. In de andere jaren klopt het. -/
theorem koningsnacht2025 :
    (besluiten.filter (!·.koningsnachtKlopt)).map (·.jaar) = [2025] ∧
    AlgemeneTermijnenwet.koningsdag 2025 = ⟨2025, 4, 26⟩ ∧
    art1_besluit2025.aangewezen ⟨.spijkenisse, true⟩ ⟨2025, 4, 25⟩ (klok 22 0) = false ∧
    art1_besluit2025.aangewezen ⟨.spijkenisse, true⟩ ⟨2025, 4, 26⟩ (klok 22 0) = true := by decide +kernel

/-- **Bevinding.** Uren na 02.00 uur, waarvoor de tabel van APV 4:2 lid 6 geen waarde heeft: elk jaar bij het Spijkenisse Festival, en in
2027 ook in de Nieuwjaarsnacht. -/
theorem naTweeUur_sinds2025 :
    [art1_besluit2025, art1_besluit2026, art1_besluit2027].map (fun b =>
      (b.tijdvakken.filter fun t => t.vanUur == 0 && decide (2 < t.totUur)).map (·.datum)) =
    [[⟨2025, 8, 30⟩, ⟨2025, 8, 31⟩], [⟨2026, 8, 29⟩, ⟨2026, 8, 30⟩],
     [⟨2027, 1, 1⟩, ⟨2027, 8, 28⟩, ⟨2027, 8, 29⟩]] := by decide +kernel

end Wetgeving.CollectieveFestiviteitenNissewaard
