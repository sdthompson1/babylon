module MainGhost
interface {
    // A ghost function cannot be the main function.
    ghost function main()
    {
    }
}
